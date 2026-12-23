import asyncio
import base64
import gc
import hashlib
import hmac
import html
import io
import json
import logging
import os
import resource
import shutil
import time
from collections import OrderedDict
from contextlib import asynccontextmanager
from typing import List, Optional

import httpx
from fastapi import FastAPI, HTTPException, Query, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import Response, StreamingResponse
from PIL import Image, ImageFilter
from pyrogram import Client, enums, filters
from pyrogram.errors import FloodWait
from pyrogram.types import CallbackQuery, InlineKeyboardButton, InlineKeyboardMarkup, Message

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
log = logging.getLogger("koyeb_stream_bot")

API_ID = int(os.getenv("API_ID", "0"))
API_HASH = os.getenv("API_HASH", "")
BOT_TOKENS = [t.strip() for t in os.getenv("BOT_TOKENS", "").split(",") if t.strip()]
STORAGE_CHANNEL_ID = int(os.getenv("STORAGE_CHANNEL_ID", "0"))
ADMIN_IDS = {int(x.strip()) for x in os.getenv("ADMIN_IDS", "").split(",") if x.strip().lstrip("-").isdigit()}

MAIN_BASE_URL = os.getenv("MAIN_BASE_URL", "").rstrip("/")
SELF_PUBLIC_URL = os.getenv("SELF_PUBLIC_URL", "").rstrip("/")

WORKER_SECRET = os.getenv("WORKER_SECRET", "change_this_super_secret")
WORKER_ID = os.getenv("WORKER_ID", "koyeb-1")

CHUNK_SIZE = 1024 * 1024
MAX_THUMB_CACHE = 180
MAX_MSG_CACHE = 400
MAX_CHUNK_CACHE = 45
MSG_TTL_SEC = 1800
SOFT_RAM_LIMIT_MB = int(os.getenv("SOFT_RAM_LIMIT_MB", "360"))

FFMPEG_BIN = shutil.which("ffmpeg")
FFPROBE_BIN = shutil.which("ffprobe")
AUTO_REMUX_MKV = os.getenv("AUTO_REMUX_MKV", "1") == "1"
AUTO_REMUX_MAX_MB = int(os.getenv("AUTO_REMUX_MAX_MB", "150"))
VIDEO_EXTS = (".mp4", ".mkv", ".webm", ".mov", ".m4v", ".avi", ".ts")

clients: List[Client] = []
client_loads: dict[int, int] = {}
client_cooldowns: dict[int, float] = {}
thumb_cache: OrderedDict[str, bytes] = OrderedDict()
msg_cache: OrderedDict[tuple[int, int], tuple[float, Message]] = OrderedDict()
chunk_cache: OrderedDict[tuple[int, int], bytes] = OrderedDict()
inflight_events: dict[tuple[int, int], asyncio.Event] = {}
inflight_hot: set[int] = set()
hot_sem = asyncio.Semaphore(1)
remux_sem = asyncio.Semaphore(1)
start_time = time.time()
sync_lock = asyncio.Lock()

# Flood-Safe Queue, Album Buffer & /bundle Sessions
dm_copy_queue: asyncio.Queue = asyncio.Queue()
queued_per_uid: dict[int, int] = {}
dm_trackers: dict[int, dict] = {}
album_buffers: dict[tuple, dict] = {}
bundle_sessions: dict[int, dict] = {}
recently_copied_ids: dict[int, float] = {}
copy_in_progress = 0
_dm_worker_task: asyncio.Task | None = None
_watchdog_task: asyncio.Task | None = None
_keepalive_task: asyncio.Task | None = None


def verify_token(token: str, exp: int, scope: str) -> bool:
    if exp < int(time.time()):
        return False
    expected = hmac.new(WORKER_SECRET.encode(), f"{scope}:{exp}".encode(), hashlib.sha256).hexdigest()
    return hmac.compare_digest(token, expected)


def get_ram_mb() -> float:
    try:
        with open("/proc/self/status", "r") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return round(int(line.split()[1]) / 1024, 1)
    except Exception:
        pass
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1)


def enforce_ram_guard():
    if get_ram_mb() > SOFT_RAM_LIMIT_MB:
        trimmed = 0
        while len(chunk_cache) > 15:
            chunk_cache.popitem(last=False)
            trimmed += 1
        while len(thumb_cache) > 60:
            thumb_cache.popitem(last=False)
            trimmed += 1
        if trimmed:
            gc.collect()


def _get_media(msg: Optional[Message]):
    if not msg:
        return None
    if msg.video:
        return msg.video
    if msg.document:
        mime = (msg.document.mime_type or "").lower()
        fname = (getattr(msg.document, "file_name", None) or "").lower()
        if mime.startswith("video/") or mime == "application/x-matroska" or fname.endswith(VIDEO_EXTS):
            return msg.document
    return None


def _is_mkv_media(media) -> bool:
    if not media:
        return False
    mime = (getattr(media, "mime_type", None) or "").lower()
    fname = (getattr(media, "file_name", None) or "").lower()
    return ("matroska" in mime) or fname.endswith(".mkv") or fname.endswith(".avi")


async def _probe_media_info(path: str) -> dict:
    info = {"vcodec": "", "acodec": "", "duration": 0, "width": 0, "height": 0}
    if not FFPROBE_BIN:
        return info
    try:
        proc = await asyncio.create_subprocess_exec(
            FFPROBE_BIN, "-v", "error",
            "-show_entries", "format=duration:stream=codec_type,codec_name,width,height",
            "-of", "json", path,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.PIPE,
        )
        stdout, _ = await asyncio.wait_for(proc.communicate(), timeout=20)
        if proc.returncode == 0 and stdout:
            data = json.loads(stdout.decode("utf-8", errors="ignore"))
            info["duration"] = int(float((data.get("format") or {}).get("duration") or 0))
            for st in (data.get("streams") or []):
                ctype = st.get("codec_type")
                if ctype == "video" and not info["vcodec"]:
                    info["vcodec"] = (st.get("codec_name") or "").lower()
                    info["width"] = int(st.get("width") or 0)
                    info["height"] = int(st.get("height") or 0)
                elif ctype == "audio" and not info["acodec"]:
                    info["acodec"] = (st.get("codec_name") or "").lower()
    except Exception:
        pass
    return info


async def _remux_to_mp4(in_path: str, out_path: str, thumb_path: str = "") -> tuple[bool, dict]:
    if not FFMPEG_BIN or not os.path.exists(in_path):
        return False, {}
    async with remux_sem:
        info = await _probe_media_info(in_path)
        vcodec = info.get("vcodec", "")
        acodec = info.get("acodec", "")
        cmd = [FFMPEG_BIN, "-y", "-i", in_path, "-map", "0:v:0", "-map", "0:a:0?", "-sn", "-dn"]
        if vcodec in ("h264", "avc1", ""):
            cmd += ["-c:v", "copy"]
        elif vcodec in ("hevc", "h265"):
            cmd += ["-c:v", "copy", "-tag:v", "hvc1"]
        else:
            cmd += ["-c:v", "copy"]
        if acodec in ("aac", "mp3", ""):
            cmd += ["-c:a", "copy"]
        else:
            cmd += ["-c:a", "aac", "-b:a", "128k", "-ac", "2"]
        cmd += ["-movflags", "+faststart", out_path]
        try:
            proc = await asyncio.create_subprocess_exec(
                *cmd, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE
            )
            await asyncio.wait_for(proc.communicate(), timeout=240)
            if proc.returncode != 0 or not os.path.exists(out_path) or os.path.getsize(out_path) < 1024:
                return False, info
            if thumb_path:
                try:
                    t_sec = min(3, max(0, info.get("duration", 0) // 4))
                    tp = await asyncio.create_subprocess_exec(
                        FFMPEG_BIN, "-y", "-ss", str(t_sec), "-i", out_path,
                        "-vframes", "1", "-q:v", "4", thumb_path,
                        stdout=asyncio.subprocess.DEVNULL, stderr=asyncio.subprocess.DEVNULL,
                    )
                    await asyncio.wait_for(tp.communicate(), timeout=20)
                except Exception:
                    pass
            return True, info
        except Exception:
            return False, info


def pick_client(exclude: set[int] | None = None) -> tuple[int, Client]:
    if not clients:
        raise HTTPException(status_code=503, detail="No active stream bots")
    now = time.time()
    excl = exclude or set()
    available = [
        (i, c) for i, c in enumerate(clients)
        if i not in excl and getattr(c, "is_connected", False) and client_cooldowns.get(i, 0) <= now
    ]
    if not available:
        available = [(i, c) for i, c in enumerate(clients) if i not in excl and getattr(c, "is_connected", False)]
    if not available:
        available = [(i, c) for i, c in enumerate(clients) if getattr(c, "is_connected", False)]
    if not available:
        raise HTTPException(status_code=503, detail="Stream bots reconnecting")
    return min(available, key=lambda x: client_loads.get(x[0], 0))


async def get_cached_message(msg_id: int, force_refresh: bool = False) -> tuple[int, Client, Message]:
    now = time.time()
    idx, cli = pick_client()
    cache_key = (idx, msg_id)

    if not force_refresh:
        cached = msg_cache.get(cache_key)
        if cached and (now - cached[0]) < MSG_TTL_SEC:
            msg_cache.move_to_end(cache_key)
            return idx, cli, cached[1]

    tried: set[int] = set()
    msg = None
    for _ in range(max(1, len(clients))):
        try:
            msg = await cli.get_messages(STORAGE_CHANNEL_ID, msg_id)
            break
        except FloodWait as fw:
            client_cooldowns[idx] = time.time() + fw.value + 2
            tried.add(idx)
            if len(tried) >= len(clients):
                raise HTTPException(status_code=429, detail="Retry shortly")
            idx, cli = pick_client(exclude=tried)
            cache_key = (idx, msg_id)

    if msg and not msg.empty:
        msg_cache[cache_key] = (now, msg)
        if len(msg_cache) > MAX_MSG_CACHE:
            msg_cache.popitem(last=False)
    return idx, cli, msg


def put_chunk_cache(msg_id: int, chunk_idx: int, data: bytes):
    if not data or len(data) > CHUNK_SIZE:
        return
    key = (msg_id, chunk_idx)
    chunk_cache[key] = data
    chunk_cache.move_to_end(key)
    while len(chunk_cache) > MAX_CHUNK_CACHE:
        chunk_cache.popitem(last=False)


async def prefetch_chunk(msg_id: int, chunk_idx: int):
    key = (msg_id, chunk_idx)
    if chunk_idx < 0 or key in chunk_cache or key in inflight_events:
        return
    if get_ram_mb() > SOFT_RAM_LIMIT_MB:
        enforce_ram_guard()
        return
    ev = asyncio.Event()
    inflight_events[key] = ev
    idx = -1
    try:
        idx, cli, msg = await get_cached_message(msg_id)
        media = _get_media(msg)
        if not media:
            return
        total_chunks = (int(media.file_size) + CHUNK_SIZE - 1) // CHUNK_SIZE
        if chunk_idx >= total_chunks:
            return
        client_loads[idx] = client_loads.get(idx, 0) + 1
        async for ch in cli.stream_media(msg, offset=chunk_idx, limit=1):
            if ch:
                put_chunk_cache(msg_id, chunk_idx, bytes(ch))
            break
    except FloodWait as fw:
        if idx >= 0:
            client_cooldowns[idx] = time.time() + fw.value + 2
    except Exception as ex:
        log.warning(f"Prefetch chunk error msg={msg_id} chunk={chunk_idx}: {ex}")
        if idx >= 0:
            msg_cache.pop((idx, msg_id), None)
    finally:
        if idx >= 0:
            client_loads[idx] = max(0, client_loads.get(idx, 1) - 1)
        if inflight_events.get(key) is ev:
            inflight_events.pop(key, None)
        ev.set()


def _sync_upload_hot_hosts(path: str, fsize: int, ttl_hours: int) -> tuple[str, int, str]:
    t_str = "72h" if ttl_hours >= 48 else ("24h" if ttl_hours >= 18 else "12h")
    hrs = 72 if t_str == "72h" else (24 if t_str == "24h" else 12)
    with httpx.Client(timeout=120, follow_redirects=True) as hc:
        try:
            with open(path, "rb") as f:
                r = hc.post(
                    "https://litterbox.catbox.moe/resources/internals/api.php",
                    data={"reqtype": "fileupload", "time": t_str},
                    files={"fileToUpload": ("video.mp4", f, "video/mp4")},
                )
            txt = r.text.strip()
            if r.status_code == 200 and txt.startswith("http"):
                return txt, hrs * 3600, "Litterbox"
        except Exception as e:
            log.warning(f"Litterbox upload failed: {e}")

        if fsize <= 125 * 1024 * 1024:
            try:
                with open(path, "rb") as f:
                    r = hc.post("https://uguu.se/upload", files={"files[]": ("video.mp4", f, "video/mp4")})
                if r.status_code == 200:
                    data = r.json()
                    files = data.get("files") or []
                    if data.get("success") and files and str(files[0].get("url", "")).startswith("http"):
                        return files[0]["url"], 3 * 3600, "Uguu"
            except Exception as e:
                log.warning(f"Uguu upload failed: {e}")

        if fsize <= 98 * 1024 * 1024:
            try:
                with open(path, "rb") as f:
                    r = hc.post("https://tmpfiles.org/api/v1/upload", files={"file": ("video.mp4", f, "video/mp4")})
                if r.status_code == 200:
                    u = ((r.json().get("data") or {}).get("url") or "").strip()
                    if u.startswith("http"):
                        return u.replace("tmpfiles.org/", "tmpfiles.org/dl/", 1), 3600, "Tmpfiles"
            except Exception as e:
                log.warning(f"Tmpfiles upload failed: {e}")
    return "", 0, ""


async def _hot_upload_task(msg_id: int, ttl_hours: int, max_mb: int):
    if msg_id in inflight_hot:
        return
    inflight_hot.add(msg_id)
    ts = int(time.time())
    tmp_path = f"/tmp/hot_{msg_id}_{ts}.dat"
    mp4_path = f"/tmp/hot_{msg_id}_{ts}.mp4"
    upload_path = tmp_path
    idx = -1
    try:
        async with hot_sem:
            enforce_ram_guard()
            idx, cli, msg = await get_cached_message(msg_id)
            media = _get_media(msg)
            if not media:
                return
            fsize_expected = int(media.file_size or 0)
            if fsize_expected <= 0 or fsize_expected > max_mb * 1024 * 1024:
                return
            if get_ram_mb() + (fsize_expected / (1024 * 1024)) > SOFT_RAM_LIMIT_MB + 100:
                return

            client_loads[idx] = client_loads.get(idx, 0) + 1
            await cli.download_media(msg, file_name=tmp_path)
            client_loads[idx] = max(0, client_loads.get(idx, 1) - 1)
            idx = -1

            if not os.path.exists(tmp_path):
                return
            if _is_mkv_media(media) and AUTO_REMUX_MKV and FFMPEG_BIN:
                ok, _ = await _remux_to_mp4(tmp_path, mp4_path)
                if ok and os.path.exists(mp4_path):
                    try:
                        os.remove(tmp_path)
                    except Exception:
                        pass
                    upload_path = mp4_path

            fsize = os.path.getsize(upload_path)
            hot_url, exp_sec, host_name = await asyncio.to_thread(_sync_upload_hot_hosts, upload_path, fsize, ttl_hours)

            if hot_url and MAIN_BASE_URL:
                async with httpx.AsyncClient(timeout=15) as hc:
                    await hc.post(
                        f"{MAIN_BASE_URL}/api/p/vip_stream_hub/hot-callback",
                        json={
                            "msg_id": msg_id,
                            "hot_url": hot_url,
                            "hot_host": host_name,
                            "hot_expires_at": int(time.time()) + exp_sec - 120,
                        },
                        headers={"X-Worker-Secret": WORKER_SECRET},
                    )
                log.info(f"Hot-cached msg {msg_id} on {host_name} ({exp_sec // 3600}h)")
    except Exception as e:
        log.warning(f"Hot-upload error for {msg_id}: {e}")
    finally:
        if idx >= 0:
            client_loads[idx] = max(0, client_loads.get(idx, 1) - 1)
        for p in (tmp_path, mp4_path):
            if os.path.exists(p):
                try:
                    os.remove(p)
                except Exception:
                    pass
        inflight_hot.discard(msg_id)


def parse_video_meta(msg: Message) -> Optional[dict]:
    media = _get_media(msg)
    if not media:
        return None

    caption = (msg.caption or "").strip()
    lines = [l.strip() for l in caption.splitlines() if l.strip()]
    raw_title = lines[0] if lines else (getattr(media, "file_name", None) or f"Video #{msg.id}")
    tags = [w.lstrip("#").capitalize() for w in caption.split() if w.startswith("#") and len(w) > 1]
    clean_title = " ".join(w for w in raw_title.split() if not w.startswith("#")).strip() or raw_title

    return {
        "msg_id": msg.id,
        "thumb_msg_id": msg.id,
        "worker_id": WORKER_ID,
        "title": clean_title[:120],
        "tags": list(dict.fromkeys(tags))[:8] or ["Latest"],
        "duration": int(getattr(media, "duration", 0) or 0),
        "file_size": int(getattr(media, "file_size", 0) or 0),
        "mime_type": getattr(media, "mime_type", None) or "video/mp4",
        "has_thumb": bool(getattr(media, "thumbs", None)),
        "created_at": int(msg.date.timestamp()) if msg.date else int(time.time()),
    }


def merge_clips_to_bundle(clips: list[dict], custom_title: str = "") -> dict:
    first = clips[0]
    thumb_clip = next((c for c in clips if c.get("has_thumb")), first)
    all_tags = []
    for c in clips:
        for t in (c.get("tags") or []):
            if t and t != "Latest" and t not in all_tags:
                all_tags.append(t)
    if not all_tags:
        all_tags = ["Latest"]

    parts = [
        {
            "msg_id": int(c["msg_id"]),
            "duration": int(c.get("duration") or 0),
            "file_size": int(c.get("file_size") or 0),
        }
        for c in clips
    ]
    total_dur = sum(p["duration"] for p in parts)
    total_size = sum(p["file_size"] for p in parts)
    title = (custom_title or first.get("title") or f"Bundle #{first['msg_id']}")[:120]

    return {
        "msg_id": int(first["msg_id"]),
        "thumb_msg_id": int(thumb_clip.get("thumb_msg_id") or thumb_clip["msg_id"]),
        "worker_id": WORKER_ID,
        "title": title,
        "tags": all_tags[:8],
        "duration": total_dur,
        "file_size": total_size,
        "mime_type": first.get("mime_type", "video/mp4"),
        "has_thumb": any(bool(c.get("has_thumb")) for c in clips),
        "parts": parts,
        "created_at": int(first.get("created_at") or time.time()),
    }


async def push_to_main(items: list[dict]):
    if not MAIN_BASE_URL or not items:
        return
    url = f"{MAIN_BASE_URL}/api/p/vip_stream_hub/ingest"
    try:
        async with httpx.AsyncClient(timeout=20) as hc:
            for i in range(0, len(items), 40):
                chunk = items[i:i + 40]
                r = await hc.post(url, json={"worker_id": WORKER_ID, "items": chunk}, headers={"X-Worker-Secret": WORKER_SECRET})
                log.info(f"Synced {len(chunk)} item(s) -> HTTP {r.status_code}")
    except Exception as e:
        log.error(f"Webhook sync error: {e}")


def _mark_copied_id(mid: int):
    now = time.time()
    recently_copied_ids[mid] = now
    if len(recently_copied_ids) > 1000:
        cutoff = now - 120
        for k in list(recently_copied_ids.keys()):
            if recently_copied_ids[k] < cutoff:
                recently_copied_ids.pop(k, None)


async def _safe_copy_to_storage(src_msg: Message, tracker: dict | None = None) -> Message:
    global copy_in_progress
    last_err = None
    for attempt in range(6):
        copy_in_progress += 1
        try:
            copied = await src_msg.copy(STORAGE_CHANNEL_ID)
            _mark_copied_id(copied.id)
            return copied
        except FloodWait as fw:
            wait_s = max(2, int(fw.value)) + 2
            log.warning(f"FloodWait during copy: sleeping {wait_s}s")
            if tracker and tracker.get("status_msg") is not None:
                try:
                    await tracker["status_msg"].edit_text(
                        f"⏳ <b>Telegram লিমিটের কারণে {wait_s} সেকেন্ড বিরতি...</b>\n"
                        f"📦 সম্পন্ন: <b>{tracker['done']} / {tracker['total']}</b>",
                        parse_mode=enums.ParseMode.HTML,
                    )
                except Exception:
                    pass
            await asyncio.sleep(wait_s)
        except Exception as ex:
            last_err = ex
            if attempt >= 4:
                raise
            await asyncio.sleep(2.0)
        finally:
            copy_in_progress = max(0, copy_in_progress - 1)
    if last_err:
        raise last_err


async def _remux_and_store_in_channel(cli: Client, src_msg: Message, tracker: dict | None = None) -> Optional[Message]:
    global copy_in_progress
    media = _get_media(src_msg)
    if not media or not FFMPEG_BIN or not AUTO_REMUX_MKV:
        return None
    fsize = int(getattr(media, "file_size", 0) or 0)
    if fsize <= 0 or fsize > AUTO_REMUX_MAX_MB * 1024 * 1024:
        return None
    if get_ram_mb() + ((fsize / (1024 * 1024)) * 2.0) > SOFT_RAM_LIMIT_MB + 100:
        return None

    ts = int(time.time())
    in_path = f"/tmp/dm_in_{src_msg.id}_{ts}.mkv"
    out_path = f"/tmp/dm_out_{src_msg.id}_{ts}.mp4"
    thumb_path = f"/tmp/dm_th_{src_msg.id}_{ts}.jpg"
    try:
        await cli.download_media(src_msg, file_name=in_path)
        if not os.path.exists(in_path):
            return None
        ok, info = await _remux_to_mp4(in_path, out_path, thumb_path)
        try:
            os.remove(in_path)
        except Exception:
            pass
        if not ok or not os.path.exists(out_path):
            return None

        orig_cap = (src_msg.caption or "").strip()
        if not orig_cap:
            orig_fn = getattr(media, "file_name", None) or ""
            if orig_fn:
                orig_cap = orig_fn.rsplit(".", 1)[0] if "." in orig_fn else orig_fn

        copy_in_progress += 1
        try:
            kwargs = {
                "chat_id": STORAGE_CHANNEL_ID,
                "video": out_path,
                "caption": orig_cap,
                "supports_streaming": True,
                "duration": info.get("duration") or int(getattr(media, "duration", 0) or 0),
                "width": info.get("width") or int(getattr(media, "width", 0) or 0),
                "height": info.get("height") or int(getattr(media, "height", 0) or 0),
            }
            if os.path.exists(thumb_path):
                kwargs["thumb"] = thumb_path
            sent = await cli.send_video(**kwargs)
            _mark_copied_id(sent.id)
            return sent
        finally:
            copy_in_progress = max(0, copy_in_progress - 1)
    except Exception as e:
        log.warning(f"DM MKV->MP4 remux fallback: {e}")
        return None
    finally:
        for p in (in_path, out_path, thumb_path):
            if os.path.exists(p):
                try:
                    os.remove(p)
                except Exception:
                    pass


def _bundle_kb(cnt: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=f"✅ ১টি পোস্ট হিসেবে সেভ করুন ({cnt} ক্লিপ)", callback_data="bnd_save")],
        [InlineKeyboardButton(text="❌ বাতিল করুন", callback_data="bnd_cancel")],
    ])


async def _update_bundle_status(cli: Client, uid: int):
    sess = bundle_sessions.get(uid)
    if not sess:
        return
    clips = sess["clips"]
    tot_dur = sum(int(c.get("duration") or 0) for c in clips)
    title_line = f"\n📝 <b>টাইটেল:</b> {html.escape(sess['title'])}" if sess.get("title") else "\n💡 <i>চাইলে এখনই নতুন টাইটেল মেসেজ করে লিখতে পারেন</i>"
    txt = (
        f"📦 <b>বান্ডেল মোড চালু আছে!</b>\n"
        f"🎞️ যুক্ত ক্লিপ: <b>{len(clips)} টি</b> (মোট সময়: <b>{tot_dur} সে.</b>){title_line}\n\n"
        f"সব ছোট ভিডিও পাঠানো শেষ হলে নিচের বাটনে চাপুন 👇"
    )
    kb = _bundle_kb(len(clips)) if clips else InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="❌ বাতিল করুন", callback_data="bnd_cancel")]
    ])
    sm = sess.get("status_msg")
    try:
        if sm is not None:
            await sm.edit_text(txt, parse_mode=enums.ParseMode.HTML, reply_markup=kb)
            return
    except Exception:
        pass
    try:
        sess["status_msg"] = await cli.send_message(sess["chat_id"], txt, parse_mode=enums.ParseMode.HTML, reply_markup=kb)
    except Exception:
        pass


async def _flush_album_later(buf_key: tuple):
    while True:
        buf = album_buffers.get(buf_key)
        if not buf:
            return
        elapsed = time.time() - buf["last_ts"]
        if elapsed >= 2.5:
            break
        await asyncio.sleep(2.6 - elapsed)

    buf = album_buffers.pop(buf_key, None)
    if not buf or not buf["clips"]:
        return

    clips = sorted(buf["clips"], key=lambda x: x["msg_id"])
    if len(clips) == 1:
        await push_to_main(clips)
    else:
        bundled = merge_clips_to_bundle(clips)
        await push_to_main([bundled])


async def dm_upload_worker():
    while True:
        try:
            first_job = await dm_copy_queue.get()
            await asyncio.sleep(0.3)
            jobs = [first_job]
            while not dm_copy_queue.empty() and len(jobs) < 300:
                jobs.append(dm_copy_queue.get_nowait())
            jobs.sort(key=lambda j: (j["uid"], j["src_msg"].id))

            for job in jobs:
                uid = job["uid"]
                src_msg: Message = job["src_msg"]
                cli: Client = job["cli"]
                trk = dm_trackers.get(uid)
                is_bundle = job.get("is_bundle", False)
                mgid = getattr(src_msg, "media_group_id", None)

                if trk and trk["status_msg"] is None and trk["total"] > 1 and not is_bundle:
                    try:
                        trk["status_msg"] = await src_msg.reply_text(
                            f"⏳ <b>{trk['total']}টি ভিডিও প্রসেস হচ্ছে...</b> (Flood-Safe মোড)",
                            parse_mode=enums.ParseMode.HTML,
                        )
                    except Exception:
                        pass

                try:
                    src_media = _get_media(src_msg)
                    copied = None
                    if _is_mkv_media(src_media) and FFMPEG_BIN and AUTO_REMUX_MKV:
                        copied = await _remux_and_store_in_channel(cli, src_msg, trk)
                    if copied is None:
                        copied = await _safe_copy_to_storage(src_msg, trk)
                        meta = parse_video_meta(src_msg)
                        if meta:
                            meta["msg_id"] = copied.id
                            meta["thumb_msg_id"] = copied.id
                    else:
                        meta = parse_video_meta(copied)

                    if meta:
                        if is_bundle and uid in bundle_sessions:
                            bundle_sessions[uid]["clips"].append(meta)
                            await _update_bundle_status(cli, uid)
                        elif mgid:
                            bkey = ("dm", uid, str(mgid))
                            if bkey not in album_buffers:
                                album_buffers[bkey] = {"clips": [], "last_ts": time.time()}
                                asyncio.create_task(_flush_album_later(bkey))
                            album_buffers[bkey]["clips"].append(meta)
                            album_buffers[bkey]["last_ts"] = time.time()
                            if trk:
                                trk["album_count"] = trk.get("album_count", 0) + 1
                        else:
                            if trk:
                                trk["single_metas"].append(meta)
                            else:
                                await push_to_main([meta])

                    if trk:
                        trk["done"] += 1
                except Exception as ex:
                    log.error(f"DM copy job error msg={src_msg.id}: {ex}")
                    if trk:
                        trk["failed"] += 1
                finally:
                    queued_per_uid[uid] = max(0, queued_per_uid.get(uid, 1) - 1)

                if trk and trk["status_msg"] is not None and not is_bundle:
                    processed = trk["done"] + trk["failed"]
                    if processed < trk["total"] and (time.time() - trk["last_edit"] >= 3.5 or processed % 5 == 0):
                        try:
                            await trk["status_msg"].edit_text(
                                f"⏳ <b>ভিডিও প্রসেসিং চলছে...</b>\n"
                                f"📦 সম্পন্ন: <b>{processed} / {trk['total']}</b> টি",
                                parse_mode=enums.ParseMode.HTML,
                            )
                            trk["last_edit"] = time.time()
                        except Exception:
                            pass

                total_cur = trk["total"] if trk else 1
                await asyncio.sleep(1.1 if total_cur > 4 else 0.45)
                if trk and (trk["done"] + trk["failed"]) % 15 == 0 and not dm_copy_queue.empty():
                    await asyncio.sleep(2.5)

            await asyncio.sleep(0.35)
            for uid_k, trk in list(dm_trackers.items()):
                if queued_per_uid.get(uid_k, 0) == 0 and (trk["done"] + trk["failed"]) >= trk["total"] and (time.time() - trk["last_ts"]) >= 0.8:
                    dm_trackers.pop(uid_k, None)
                    metas = trk.get("single_metas") or []
                    if metas:
                        await push_to_main(metas)
                    alb_n = trk.get("album_count", 0)
                    fail_n = trk["failed"]
                    if trk["done"] == 1 and len(metas) == 1:
                        m0 = metas[0]
                        msg_txt = (
                            f"✅ <b>Online Stream-এ যুক্ত হয়েছে!</b>\n"
                            f"🎬 <b>Title:</b> {html.escape(m0['title'])}\n"
                            f"🆔 <b>Msg ID:</b> <code>{m0['msg_id']}</code>"
                        )
                    else:
                        alb_note = f"\n🎞️ অ্যালবাম ক্লিপ (১ পোস্টে বান্ডেল): <b>{alb_n} টি</b>" if alb_n else ""
                        fail_note = f"\n⚠️ ব্যর্থ: <b>{fail_n} টি</b>" if fail_n else ""
                        msg_txt = (
                            f"✅ <b>বাল্ক আপলোড সম্পন্ন!</b>\n"
                            f"📦 মোট সেভ হয়েছে: <b>{trk['done']} টি</b> ভিডিও{alb_note}{fail_note}"
                        )
                    try:
                        if trk["status_msg"] is not None:
                            await trk["status_msg"].edit_text(msg_txt, parse_mode=enums.ParseMode.HTML)
                        elif trk.get("last_msg"):
                            await trk["last_msg"].reply_text(msg_txt, parse_mode=enums.ParseMode.HTML)
                    except Exception:
                        pass
        except Exception as e:
            log.error(f"dm_upload_worker error: {e}")
            await asyncio.sleep(1.5)


async def start_clients():
    global clients
    await stop_clients()
    msg_cache.clear()
    new_clients = []
    for i, token in enumerate(BOT_TOKENS):
        cli = Client(
            name=f"worker_{WORKER_ID}_{i}",
            api_id=API_ID,
            api_hash=API_HASH,
            bot_token=token,
            in_memory=True,
            no_updates=(i > 0),
            workers=8,
        )
        if i == 0:
            @cli.on_message(filters.chat(STORAGE_CHANNEL_ID) & (filters.video | filters.document))
            async def on_channel_video(_client: Client, message: Message):
                if copy_in_progress > 0:
                    await asyncio.sleep(0.35)
                if message.id in recently_copied_ids:
                    return
                meta = parse_video_meta(message)
                if not meta:
                    return
                mgid = getattr(message, "media_group_id", None)
                if mgid:
                    bkey = ("ch", STORAGE_CHANNEL_ID, str(mgid))
                    if bkey not in album_buffers:
                        album_buffers[bkey] = {"clips": [], "last_ts": time.time()}
                        asyncio.create_task(_flush_album_later(bkey))
                    album_buffers[bkey]["clips"].append(meta)
                    album_buffers[bkey]["last_ts"] = time.time()
                else:
                    await push_to_main([meta])

            @cli.on_message(filters.command(["bundle"]) & filters.private)
            async def cmd_bundle(client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                parts = (message.text or "").split(maxsplit=1)
                custom_title = parts[1].strip()[:120] if len(parts) > 1 else ""
                bundle_sessions[uid] = {
                    "active": True,
                    "title": custom_title,
                    "clips": [],
                    "chat_id": message.chat.id,
                    "status_msg": None,
                }
                await _update_bundle_status(client, uid)

            @cli.on_message(filters.command(["donebundle"]) & filters.private)
            async def cmd_done_bundle(_client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                sess = bundle_sessions.get(uid)
                if not sess or not sess["clips"]:
                    await message.reply_text("⚠️ বান্ডেলে এখনো কোনো ভিডিও দেওয়া হয়নি! প্রথমে `/bundle` দিয়ে ভিডিও পাঠান।")
                    return
                clips = sess["clips"]
                bundled = merge_clips_to_bundle(clips, sess.get("title", ""))
                bundle_sessions.pop(uid, None)
                await push_to_main([bundled])
                await message.reply_text(
                    f"🎉 <b>বান্ডেল পোস্ট সেভ হয়েছে!</b>\n"
                    f"🎬 <b>Title:</b> {html.escape(bundled['title'])}\n"
                    f"🎞️ <b>মোট ক্লিপ:</b> {len(clips)} টি (মোট {bundled['duration']} সে.)",
                    parse_mode=enums.ParseMode.HTML,
                )

            @cli.on_callback_query(filters.regex(r"^bnd_"))
            async def cb_bundle_actions(_client: Client, call: CallbackQuery):
                uid = call.from_user.id if call.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    await call.answer("Admin only", show_alert=True)
                    return
                act = call.data
                if act == "bnd_cancel":
                    bundle_sessions.pop(uid, None)
                    await call.message.edit_text("🗑️ বান্ডেল মোড বাতিল করা হয়েছে।")
                    await call.answer("বাতিল হয়েছে")
                    return
                if act == "bnd_save":
                    sess = bundle_sessions.get(uid)
                    if not sess or not sess["clips"]:
                        await call.answer("⚠️ অন্তত ১টি ভিডিও পাঠান!", show_alert=True)
                        return
                    clips = sess["clips"]
                    bundled = merge_clips_to_bundle(clips, sess.get("title", ""))
                    bundle_sessions.pop(uid, None)
                    await push_to_main([bundled])
                    await call.message.edit_text(
                        f"🎉 <b>বান্ডেল পোস্ট সেভ হয়েছে!</b>\n"
                        f"🎬 <b>Title:</b> {html.escape(bundled['title'])}\n"
                        f"🎞️ <b>মোট ক্লিপ:</b> {len(clips)} টি (মোট {bundled['duration']} সে.)",
                        parse_mode=enums.ParseMode.HTML,
                    )
                    await call.answer("✅ সেভ হয়েছে!")

            @cli.on_message(filters.private & (filters.video | filters.document))
            async def on_private_admin_video(client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                if not _get_media(message):
                    return

                is_bundle = uid in bundle_sessions
                if not is_bundle:
                    trk = dm_trackers.get(uid)
                    if trk is None:
                        trk = {
                            "total": 0,
                            "done": 0,
                            "failed": 0,
                            "album_count": 0,
                            "single_metas": [],
                            "status_msg": None,
                            "last_msg": message,
                            "last_ts": time.time(),
                            "last_edit": 0.0,
                        }
                        dm_trackers[uid] = trk
                    trk["total"] += 1
                    trk["last_ts"] = time.time()
                    trk["last_msg"] = message

                queued_per_uid[uid] = queued_per_uid.get(uid, 0) + 1
                dm_copy_queue.put_nowait({
                    "uid": uid,
                    "src_msg": message,
                    "cli": client,
                    "is_bundle": is_bundle,
                })

            @cli.on_message(filters.private & filters.text & ~filters.command(["start", "status", "bundle", "donebundle"]))
            async def on_bundle_title_text(client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if uid in bundle_sessions and (not ADMIN_IDS or uid in ADMIN_IDS):
                    bundle_sessions[uid]["title"] = (message.text or "").strip()[:120]
                    await _update_bundle_status(client, uid)

            @cli.on_message(filters.command(["start", "status"]) & filters.private)
            async def cmd_status(_client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    await message.reply_text("🎬 এই বটটি শুধুমাত্র ভিডিও স্ট্রিমিংয়ের জন্য ব্যবহৃত হয়।")
                    return
                ff_status = "✅ Active" if FFMPEG_BIN else "❌ Not Installed"
                await message.reply_text(
                    f"✅ <b>Stream Worker <code>{html.escape(WORKER_ID)}</code> Active</b>\n"
                    f"🤖 Bot Pool: <b>{len(clients)}</b> টি | Active: <b>{sum(client_loads.values())}</b>\n"
                    f"💾 RAM: <b>{get_ram_mb()} MB</b> | Chunks Cached: <b>{len(chunk_cache)}</b>\n"
                    f"🎞️ MKV→MP4: {ff_status} | ⏱️ Uptime: <b>{int(time.time() - start_time)}s</b>\n\n"
                    f"📦 একসাথে ছোট ক্লিপ ১ পোস্ট করতে লিখুন: <code>/bundle</code>",
                    parse_mode=enums.ParseMode.HTML,
                )

        await cli.start()
        new_clients.append(cli)
        client_loads[i] = 0
        log.info(f"Started stream bot pool index {i}")
    clients = new_clients


async def stop_clients():
    global clients
    for cli in clients:
        try:
            if getattr(cli, "is_connected", False):
                await cli.stop()
        except Exception:
            pass
    clients = []


async def watchdog_loop():
    while True:
        await asyncio.sleep(20)
        try:
            enforce_ram_guard()
            dead = [i for i, c in enumerate(clients) if not getattr(c, "is_connected", False)]
            if dead or not clients:
                log.warning(f"Watchdog reconnecting bot pool {dead}...")
                await start_clients()
        except Exception as e:
            log.error(f"Watchdog error: {e}")


async def mutual_keep_alive_loop():
    await asyncio.sleep(25)
    while True:
        async with httpx.AsyncClient(timeout=10) as hc:
            if SELF_PUBLIC_URL:
                try:
                    await hc.get(f"{SELF_PUBLIC_URL}/health")
                except Exception:
                    pass
            if MAIN_BASE_URL:
                try:
                    await hc.get(f"{MAIN_BASE_URL}/health")
                except Exception:
                    pass
        await asyncio.sleep(180)


@asynccontextmanager
async def lifespan(_app: FastAPI):
    global _dm_worker_task, _watchdog_task, _keepalive_task
    if not API_ID or not API_HASH or not BOT_TOKENS or not STORAGE_CHANNEL_ID:
        log.error("Missing required ENV: API_ID, API_HASH, BOT_TOKENS, STORAGE_CHANNEL_ID")
    else:
        await start_clients()
    if _dm_worker_task is None or _dm_worker_task.done():
        _dm_worker_task = asyncio.create_task(dm_upload_worker())
    if _watchdog_task is None or _watchdog_task.done():
        _watchdog_task = asyncio.create_task(watchdog_loop())
    if _keepalive_task is None or _keepalive_task.done():
        _keepalive_task = asyncio.create_task(mutual_keep_alive_loop())
    yield
    for t in (_dm_worker_task, _watchdog_task, _keepalive_task):
        if t and not t.done():
            t.cancel()
    await stop_clients()


app = FastAPI(title="Koyeb Turbo Stream Worker", lifespan=lifespan)
app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["GET", "HEAD", "POST", "OPTIONS"],
    allow_headers=["*"],
    expose_headers=["Content-Range", "Accept-Ranges", "Content-Length", "ETag"],
)


@app.get("/health")
async def health():
    connected = sum(1 for c in clients if getattr(c, "is_connected", False))
    return {
        "status": "ok" if connected > 0 else "unhealthy",
        "worker_id": WORKER_ID,
        "bots_total": len(clients),
        "bots_connected": connected,
        "active_streams": sum(client_loads.values()),
        "cached_chunks": len(chunk_cache),
        "ffmpeg": bool(FFMPEG_BIN),
        "ram_mb": get_ram_mb(),
        "uptime_sec": int(time.time() - start_time),
    }


@app.post("/sys/prewarm/{msg_id}")
async def prewarm_video(msg_id: int, secret: str = Query(...)):
    if not hmac.compare_digest(secret, WORKER_SECRET):
        raise HTTPException(status_code=403, detail="Forbidden")
    _, _, msg = await get_cached_message(msg_id)
    media = _get_media(msg)
    if not media:
        return {"ok": False}
    last_chunk = max(0, (int(media.file_size) - 1) // CHUNK_SIZE)
    asyncio.create_task(prefetch_chunk(msg_id, 0))
    if last_chunk > 0:
        asyncio.create_task(prefetch_chunk(msg_id, last_chunk))
    if last_chunk > 1:
        asyncio.create_task(prefetch_chunk(msg_id, 1))
    return {"ok": True}


@app.post("/sys/hot-upload/{msg_id}")
async def trigger_hot_upload(
    msg_id: int,
    secret: str = Query(...),
    ttl_hours: int = Query(72),
    max_mb: int = Query(150),
):
    if not hmac.compare_digest(secret, WORKER_SECRET):
        raise HTTPException(status_code=403, detail="Forbidden")
    asyncio.create_task(_hot_upload_task(msg_id, ttl_hours, max_mb))
    return {"ok": True, "queued": True}


@app.post("/sys/soft-reset")
async def soft_reset(secret: str = Query(...)):
    if not hmac.compare_digest(secret, WORKER_SECRET):
        raise HTTPException(status_code=403, detail="Forbidden")
    await start_clients()
    return {"ok": True, "action": "soft_reset"}


@app.post("/sys/hard-restart")
async def hard_restart(secret: str = Query(...)):
    if not hmac.compare_digest(secret, WORKER_SECRET):
        raise HTTPException(status_code=403, detail="Forbidden")
    asyncio.get_event_loop().call_later(0.4, lambda: os._exit(1))
    return {"ok": True, "action": "hard_restart"}


@app.post("/sys/upload-thumb")
async def sys_upload_thumb(request: Request, secret: str = Query(...)):
    if not hmac.compare_digest(secret, WORKER_SECRET):
        raise HTTPException(status_code=403, detail="Forbidden")
    body = await request.json()
    msg_id = int(body.get("msg_id", 0))
    photo_b64 = str(body.get("photo_base64", ""))
    if "," in photo_b64:
        photo_b64 = photo_b64.split(",", 1)[1]
    raw_bytes = base64.b64decode(photo_b64)

    img = Image.open(io.BytesIO(raw_bytes)).convert("RGB")
    img.thumbnail((1280, 720), Image.Resampling.LANCZOS)
    out = io.BytesIO()
    img.save(out, format="JPEG", quality=85, optimize=True)
    bio = io.BytesIO(out.getvalue())
    bio.name = f"thumb_{msg_id}.jpg"

    _, cli = pick_client()
    sent = await cli.send_photo(STORAGE_CHANNEL_ID, photo=bio, caption=f"🖼️ Custom Thumb for #{msg_id}")
    for k in list(thumb_cache.keys()):
        if k.startswith(f"{msg_id}:") or k.startswith(f"{sent.id}:"):
            thumb_cache.pop(k, None)
    return {"ok": True, "thumb_msg_id": sent.id}


@app.post("/sys/backfill")
async def sys_backfill(secret: str = Query(...), start_id: int = Query(1), end_id: int = Query(150)):
    if not hmac.compare_digest(secret, WORKER_SECRET):
        raise HTTPException(status_code=403, detail="Forbidden")
    if end_id < start_id or (end_id - start_id) > 600:
        raise HTTPException(status_code=400, detail="Max 600 messages per sync call")
    async with sync_lock:
        _, cli = pick_client()
        items = []
        cur = start_id
        while cur <= end_id:
            chunk_end = min(end_id, cur + 99)
            ids = list(range(cur, chunk_end + 1))
            try:
                msgs = await cli.get_messages(STORAGE_CHANNEL_ID, ids)
            except FloodWait as fw:
                await asyncio.sleep(fw.value + 2)
                msgs = await cli.get_messages(STORAGE_CHANNEL_ID, ids)
            for m in msgs:
                if m and not m.empty:
                    meta = parse_video_meta(m)
                    if meta:
                        items.append(meta)
            cur = chunk_end + 1
            if cur <= end_id:
                await asyncio.sleep(0.8)
        await push_to_main(items)
        return {"ok": True, "synced": len(items)}


@app.get("/thumb/{thumb_msg_id}")
async def get_thumb(
    request: Request,
    thumb_msg_id: int,
    token: str = Query(...),
    exp: int = Query(...),
    blur: int = Query(1),
):
    if not verify_token(token, exp, f"thumb:{thumb_msg_id}:{blur}"):
        raise HTTPException(status_code=403, detail="Invalid/Expired token")

    etag = f'"{thumb_msg_id}-{blur}"'
    if request.headers.get("if-none-match") == etag:
        return Response(
            status_code=304,
            headers={"Cache-Control": "public, max-age=86400, stale-while-revalidate=3600", "ETag": etag},
        )

    cache_key = f"{thumb_msg_id}:{blur}"
    if cache_key in thumb_cache:
        thumb_cache.move_to_end(cache_key)
        return Response(
            content=thumb_cache[cache_key],
            media_type="image/jpeg",
            headers={"Cache-Control": "public, max-age=86400, stale-while-revalidate=3600", "ETag": etag},
        )

    idx, cli, msg = await get_cached_message(thumb_msg_id)
    try:
        if not msg or msg.empty:
            raise HTTPException(status_code=404, detail="Not found")
        file_id = msg.photo.file_id if msg.photo else None
        if not file_id:
            media = _get_media(msg)
            if media and getattr(media, "thumbs", None):
                file_id = media.thumbs[0].file_id
        if not file_id:
            raise HTTPException(status_code=404, detail="No thumbnail")

        bio = await cli.download_media(file_id, in_memory=True)
        raw_bytes = bytes(bio.getvalue())
        if blur == 1:
            img = Image.open(io.BytesIO(raw_bytes)).convert("RGB").filter(ImageFilter.GaussianBlur(radius=24))
            out = io.BytesIO()
            img.save(out, format="JPEG", quality=62)
            final_bytes = out.getvalue()
        else:
            final_bytes = raw_bytes

        thumb_cache[cache_key] = final_bytes
        if len(thumb_cache) > MAX_THUMB_CACHE:
            thumb_cache.popitem(last=False)
        return Response(
            content=final_bytes,
            media_type="image/jpeg",
            headers={"Cache-Control": "public, max-age=86400, stale-while-revalidate=3600", "ETag": etag},
        )
    except FloodWait as fw:
        client_cooldowns[idx] = time.time() + fw.value + 2
        raise HTTPException(status_code=429, detail="Retry")
    except Exception as ex:
        log.warning(f"Thumb fetch error msg={thumb_msg_id} bot={idx}: {ex}")
        msg_cache.pop((idx, thumb_msg_id), None)
        raise HTTPException(status_code=404, detail="Thumbnail unavailable")


@app.api_route("/stream/{msg_id}", methods=["GET", "HEAD"])
async def stream_video(
    request: Request,
    msg_id: int,
    token: str = Query(...),
    exp: int = Query(...),
):
    if not verify_token(token, exp, f"stream:{msg_id}"):
        raise HTTPException(status_code=403, detail="VIP or Ad-Pass expired")

    idx, cli, msg = await get_cached_message(msg_id)
    media = _get_media(msg)
    if not media:
        raise HTTPException(status_code=404, detail="Video not found")

    file_size = int(media.file_size)
    mime_type = getattr(media, "mime_type", None) or "video/mp4"

    range_header = request.headers.get("range")
    if range_header and range_header.startswith("bytes="):
        try:
            part = range_header.replace("bytes=", "").split(",")[0].strip()
            start_s, end_s = part.split("-", 1)
            if start_s == "" and end_s != "":
                from_bytes = max(0, file_size - int(end_s))
                until_bytes = file_size - 1
            else:
                from_bytes = int(start_s) if start_s else 0
                until_bytes = int(end_s) if end_s else file_size - 1
        except ValueError:
            return Response(status_code=416, headers={"Content-Range": f"bytes */{file_size}"})
    else:
        from_bytes = 0
        until_bytes = file_size - 1

    if from_bytes < 0 or from_bytes >= file_size or until_bytes < from_bytes:
        return Response(status_code=416, headers={"Content-Range": f"bytes */{file_size}"})

    until_bytes = min(until_bytes, file_size - 1)
    content_length = until_bytes - from_bytes + 1
    headers = {
        "Content-Range": f"bytes {from_bytes}-{until_bytes}/{file_size}",
        "Accept-Ranges": "bytes",
        "Content-Length": str(content_length),
        "Content-Disposition": "inline",
        "Cache-Control": "no-store",
    }
    status_code = 206 if range_header else 200
    if request.method == "HEAD":
        return Response(status_code=status_code, media_type=mime_type, headers=headers)

    start_chunk = from_bytes // CHUNK_SIZE
    end_chunk = until_bytes // CHUNK_SIZE
    first_part_cut = from_bytes % CHUNK_SIZE
    last_part_cut = (until_bytes % CHUNK_SIZE) + 1
    total_chunks = (file_size + CHUNK_SIZE - 1) // CHUNK_SIZE

    async def byte_generator():
        client_loads[idx] = client_loads.get(idx, 0) + 1
        cur = start_chunk
        active_cli = cli
        active_msg = msg
        my_events: dict[tuple[int, int], asyncio.Event] = {}

        def _release_event(k: tuple[int, int]):
            ev = my_events.pop(k, None)
            if ev is not None:
                if inflight_events.get(k) is ev:
                    inflight_events.pop(k, None)
                ev.set()

        def _release_all():
            for k in list(my_events.keys()):
                _release_event(k)

        try:
            while cur <= end_chunk:
                key = (msg_id, cur)
                cached_bytes = chunk_cache.get(key)
                if cached_bytes is not None:
                    chunk_cache.move_to_end(key)
                    s_cut = first_part_cut if cur == start_chunk else 0
                    e_cut = last_part_cut if cur == end_chunk else len(cached_bytes)
                    yield cached_bytes[s_cut:e_cut]
                    cur += 1
                    continue

                existing_ev = inflight_events.get(key)
                if existing_ev is not None:
                    try:
                        await asyncio.wait_for(existing_ev.wait(), timeout=20.0)
                    except asyncio.TimeoutError:
                        pass
                    cached_bytes = chunk_cache.get(key)
                    if cached_bytes is not None:
                        chunk_cache.move_to_end(key)
                        s_cut = first_part_cut if cur == start_chunk else 0
                        e_cut = last_part_cut if cur == end_chunk else len(cached_bytes)
                        yield cached_bytes[s_cut:e_cut]
                        cur += 1
                        continue

                run_end = cur
                while run_end < end_chunk:
                    nxt = (msg_id, run_end + 1)
                    if nxt in chunk_cache or nxt in inflight_events:
                        break
                    run_end += 1

                for c in range(cur, run_end + 1):
                    ck = (msg_id, c)
                    if ck not in inflight_events:
                        ev = asyncio.Event()
                        inflight_events[ck] = ev
                        my_events[ck] = ev

                rem_count = (run_end - cur) + 1
                try:
                    async for raw_chunk in active_cli.stream_media(active_msg, offset=cur, limit=rem_count):
                        if not raw_chunk or cur > run_end:
                            break
                        ch_bytes = bytes(raw_chunk)
                        put_chunk_cache(msg_id, cur, ch_bytes)
                        _release_event(ck=(msg_id, cur)) if False else _release_event((msg_id, cur))
                        s_cut = first_part_cut if cur == start_chunk else 0
                        e_cut = last_part_cut if cur == end_chunk else len(ch_bytes)
                        yield ch_bytes[s_cut:e_cut]
                        cur += 1
                except Exception as stream_err:
                    log.warning(f"Stream retry msg={msg_id} bot={idx}: {stream_err}")
                    msg_cache.pop((idx, msg_id), None)
                    if cur <= run_end:
                        fresh_msg = await active_cli.get_messages(STORAGE_CHANNEL_ID, msg_id)
                        if fresh_msg and not fresh_msg.empty:
                            msg_cache[(idx, msg_id)] = (time.time(), fresh_msg)
                            rem2 = (end_chunk - cur) + 1
                            async for raw_chunk in active_cli.stream_media(fresh_msg, offset=cur, limit=rem2):
                                if not raw_chunk or cur > run_end:
                                    break
                                ch_bytes = bytes(raw_chunk)
                                put_chunk_cache(msg_id, cur, ch_bytes)
                                _release_event((msg_id, cur))
                                s_cut = first_part_cut if cur == start_chunk else 0
                                e_cut = last_part_cut if cur == end_chunk else len(ch_bytes)
                                yield ch_bytes[s_cut:e_cut]
                                cur += 1
                finally:
                    _release_all()

                if cur <= run_end:
                    break

            if end_chunk + 1 < total_chunks:
                asyncio.create_task(prefetch_chunk(msg_id, end_chunk + 1))
        except FloodWait as fw:
            client_cooldowns[idx] = time.time() + fw.value + 2
        except Exception as e:
            log.error(f"Stream fatal error msg={msg_id} bot={idx}: {e}")
        finally:
            _release_all()
            client_loads[idx] = max(0, client_loads.get(idx, 1) - 1)

    return StreamingResponse(byte_generator(), status_code=status_code, media_type=mime_type, headers=headers)
