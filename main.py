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
import re
import resource
import shutil
import sqlite3
import time
from collections import OrderedDict
from contextlib import asynccontextmanager
from typing import Any, List, Optional

import httpx
from fastapi import FastAPI, Header, HTTPException, Query, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import HTMLResponse, Response, StreamingResponse
from PIL import Image, ImageFilter
from pyrogram import Client, enums, filters
from pyrogram.errors import FloodWait
from pyrogram.types import (
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputMediaDocument,
    Message,
)

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
log = logging.getLogger("koyeb_stream_hub")

API_ID = int(os.getenv("API_ID", "0"))
API_HASH = os.getenv("API_HASH", "")
BOT_TOKENS = [t.strip() for t in os.getenv("BOT_TOKENS", "").split(",") if t.strip()]
STORAGE_CHANNEL_ID = int(os.getenv("STORAGE_CHANNEL_ID", "0"))
ADMIN_IDS = {int(x.strip()) for x in os.getenv("ADMIN_IDS", "").split(",") if x.strip().lstrip("-").isdigit()}

SELF_PUBLIC_URL = os.getenv("SELF_PUBLIC_URL", "").rstrip("/")
WORKER_SECRET = os.getenv("WORKER_SECRET", "change_this_super_secret")
ADMIN_PASSWORD = os.getenv("ADMIN_PASSWORD", "") or WORKER_SECRET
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
DB_PATH = "/tmp/stream_hub.db"
BACKUP_TAG = "#VSH_HUB_BACKUP_DO_NOT_DELETE"

DEFAULT_SETTINGS: dict[str, Any] = {
    "site_title": "VIP Stream Hub",
    "blogger_url": "",
    "notify_channels": "",
    "notify_blur_thumb": False,
    "auto_publish": False,
    "enable_age_gate": True,
    "age_gate_text": "",
    "unlock_mode": "every_click",  # every_click | ad_unlock | direct_play
    "ad_timer": 5,
    "unlock_hours": 1,
    "banner_ad_code": "",
    "native_ad_code": "",
    "popunder_ad_code": "",
    "direct_links": "",
    "ad_every_n": 4,
    "enable_hot_cache": True,
    "hot_views_threshold": 2,
    "hot_ttl_hours": 72,
    "hot_max_mb": 150,
    "backup_msg_id": 0,
    "last_admin_chat_id": 0,
}

clients: List[Client] = []
client_loads: dict[int, int] = {}
client_cooldowns: dict[int, float] = {}
thumb_cache: OrderedDict[str, bytes] = OrderedDict()
msg_cache: OrderedDict[tuple[int, int], tuple[float, Message]] = OrderedDict()
chunk_cache: OrderedDict[tuple[int, int], bytes] = OrderedDict()

feed_cache: OrderedDict[tuple, tuple[float, dict]] = OrderedDict()
video_doc_cache: OrderedDict[int, tuple[float, dict]] = OrderedDict()
settings_cache: tuple[float, dict] | None = None
pending_views: dict[int, int] = {}

inflight_events: dict[tuple[int, int], asyncio.Event] = {}
inflight_hot: set[int] = set()
hot_sem = asyncio.Semaphore(1)
remux_sem = asyncio.Semaphore(1)
start_time = time.time()
sync_lock = asyncio.Lock()
_backup_task: asyncio.Task | None = None

dm_copy_queue: asyncio.Queue = asyncio.Queue()
queued_per_uid: dict[int, int] = {}
dm_trackers: dict[int, dict] = {}
album_buffers: dict[tuple, dict] = {}
bundle_sessions: dict[int, dict] = {}
pending_admin_input: dict[int, dict] = {}
recently_copied_ids: dict[int, float] = {}
copy_in_progress = 0
_dm_worker_task: asyncio.Task | None = None
_watchdog_task: asyncio.Task | None = None
_keepalive_task: asyncio.Task | None = None
_views_flush_task: asyncio.Task | None = None
_hot_attempt_ts: dict[int, float] = {}


# ─────────────────────────── SQLite + Cache + Cloud Backup ───────────────────────────

def _db_conn() -> sqlite3.Connection:
    conn = sqlite3.connect(DB_PATH, check_same_thread=False, timeout=10.0)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("PRAGMA busy_timeout=5000")
    return conn


def init_db():
    conn = _db_conn()
    try:
        conn.executescript("""
            CREATE TABLE IF NOT EXISTS videos (
                msg_id INTEGER PRIMARY KEY,
                thumb_msg_id INTEGER NOT NULL,
                title TEXT NOT NULL,
                tags TEXT NOT NULL DEFAULT '["Latest"]',
                duration INTEGER NOT NULL DEFAULT 0,
                file_size INTEGER NOT NULL DEFAULT 0,
                mime_type TEXT NOT NULL DEFAULT 'video/mp4',
                has_thumb INTEGER NOT NULL DEFAULT 1,
                parts TEXT NOT NULL DEFAULT '[]',
                views INTEGER NOT NULL DEFAULT 0,
                likes INTEGER NOT NULL DEFAULT 0,
                hot_url TEXT NOT NULL DEFAULT '',
                hot_host TEXT NOT NULL DEFAULT '',
                hot_expires_at INTEGER NOT NULL DEFAULT 0,
                created_at INTEGER NOT NULL,
                status TEXT NOT NULL DEFAULT 'published'
            );
            CREATE INDEX IF NOT EXISTS idx_videos_status_created ON videos(status, created_at DESC);
            CREATE TABLE IF NOT EXISTS settings (
                k TEXT PRIMARY KEY,
                v TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS likes (
                msg_id INTEGER NOT NULL,
                visitor_id TEXT NOT NULL,
                PRIMARY KEY (msg_id, visitor_id)
            );
        """)
        conn.commit()
    finally:
        conn.close()


def _invalidate_site_caches(msg_id: int | None = None):
    feed_cache.clear()
    if msg_id is None:
        video_doc_cache.clear()
    else:
        video_doc_cache.pop(msg_id, None)


def db_get_settings() -> dict[str, Any]:
    global settings_cache
    now = time.time()
    if settings_cache and (now - settings_cache[0]) < 15.0:
        return settings_cache[1]
    out = dict(DEFAULT_SETTINGS)
    conn = _db_conn()
    try:
        for row in conn.execute("SELECT k, v FROM settings"):
            k, v = row["k"], row["v"]
            if k in out:
                try:
                    out[k] = json.loads(v)
                except Exception:
                    out[k] = v
    finally:
        conn.close()
    settings_cache = (now, out)
    return out


def db_save_settings(patch: dict[str, Any], backup: bool = True):
    global settings_cache
    conn = _db_conn()
    try:
        for k, v in patch.items():
            if k in DEFAULT_SETTINGS:
                conn.execute(
                    "INSERT INTO settings(k, v) VALUES(?, ?) ON CONFLICT(k) DO UPDATE SET v=excluded.v",
                    (k, json.dumps(v, ensure_ascii=False)),
                )
        conn.commit()
    finally:
        conn.close()
    settings_cache = None
    _invalidate_site_caches()
    if backup:
        schedule_cloud_backup()


def _remember_admin_chat(chat_id: int):
    if chat_id <= 0:
        return
    cfg = db_get_settings()
    if int(cfg.get("last_admin_chat_id") or 0) != chat_id:
        db_save_settings({"last_admin_chat_id": chat_id}, backup=False)


def _row_to_video(r: sqlite3.Row) -> dict:
    return {
        "msg_id": int(r["msg_id"]),
        "thumb_msg_id": int(r["thumb_msg_id"]),
        "title": r["title"],
        "tags": json.loads(r["tags"] or '["Latest"]'),
        "duration": int(r["duration"]),
        "file_size": int(r["file_size"]),
        "mime_type": r["mime_type"],
        "has_thumb": bool(r["has_thumb"]),
        "parts": json.loads(r["parts"] or "[]"),
        "views": int(r["views"]),
        "likes": int(r["likes"]),
        "hot_url": r["hot_url"],
        "hot_host": r["hot_host"],
        "hot_expires_at": int(r["hot_expires_at"]),
        "created_at": int(r["created_at"]),
        "status": r["status"],
    }


def db_upsert_video(item: dict, status: str = "published", backup: bool = True):
    conn = _db_conn()
    mid = int(item["msg_id"])
    try:
        existing = conn.execute("SELECT msg_id FROM videos WHERE msg_id=?", (mid,)).fetchone()
        tags_j = json.dumps(item.get("tags") or ["Latest"], ensure_ascii=False)
        parts_j = json.dumps(item.get("parts") or [], ensure_ascii=False)
        if existing:
            conn.execute(
                """UPDATE videos SET thumb_msg_id=?, title=?, tags=?, duration=?, file_size=?, mime_type=?,
                   has_thumb=?, parts=?, status=? WHERE msg_id=?""",
                (
                    int(item.get("thumb_msg_id") or mid),
                    str(item.get("title") or f"Video #{mid}")[:120],
                    tags_j,
                    int(item.get("duration") or 0),
                    int(item.get("file_size") or 0),
                    str(item.get("mime_type") or "video/mp4"),
                    1 if item.get("has_thumb", True) else 0,
                    parts_j,
                    status,
                    mid,
                ),
            )
        else:
            conn.execute(
                """INSERT INTO videos(msg_id, thumb_msg_id, title, tags, duration, file_size, mime_type,
                   has_thumb, parts, views, likes, hot_url, hot_host, hot_expires_at, created_at, status)
                   VALUES(?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                (
                    mid,
                    int(item.get("thumb_msg_id") or mid),
                    str(item.get("title") or f"Video #{mid}")[:120],
                    tags_j,
                    int(item.get("duration") or 0),
                    int(item.get("file_size") or 0),
                    str(item.get("mime_type") or "video/mp4"),
                    1 if item.get("has_thumb", True) else 0,
                    parts_j,
                    int(item.get("views") or 0),
                    int(item.get("likes") or 0),
                    str(item.get("hot_url") or ""),
                    str(item.get("hot_host") or ""),
                    int(item.get("hot_expires_at") or 0),
                    int(item.get("created_at") or time.time()),
                    status,
                ),
            )
        conn.commit()
    finally:
        conn.close()
    _invalidate_site_caches(mid)
    if backup:
        schedule_cloud_backup()


def db_get_video(msg_id: int, use_cache: bool = True) -> Optional[dict]:
    now = time.time()
    if use_cache:
        c = video_doc_cache.get(msg_id)
        if c and (now - c[0]) < 30.0:
            video_doc_cache.move_to_end(msg_id)
            return c[1]
    conn = _db_conn()
    try:
        r = conn.execute("SELECT * FROM videos WHERE msg_id=?", (msg_id,)).fetchone()
        doc = _row_to_video(r) if r else None
    finally:
        conn.close()
    if doc:
        video_doc_cache[msg_id] = (now, doc)
        while len(video_doc_cache) > 600:
            video_doc_cache.popitem(last=False)
    return doc


def db_update_video_fields(msg_id: int, backup: bool = True, **fields):
    if not fields:
        return
    conn = _db_conn()
    try:
        cols = []
        vals = []
        for k, v in fields.items():
            if k in ("tags", "parts"):
                v = json.dumps(v, ensure_ascii=False)
            elif k == "has_thumb":
                v = 1 if v else 0
            cols.append(f"{k}=?")
            vals.append(v)
        vals.append(msg_id)
        conn.execute(f"UPDATE videos SET {', '.join(cols)} WHERE msg_id=?", vals)
        conn.commit()
    finally:
        conn.close()
    _invalidate_site_caches(msg_id)
    if backup:
        schedule_cloud_backup()


def db_delete_video(msg_id: int):
    pending_views.pop(msg_id, None)
    conn = _db_conn()
    try:
        conn.execute("DELETE FROM videos WHERE msg_id=?", (msg_id,))
        conn.execute("DELETE FROM likes WHERE msg_id=?", (msg_id,))
        conn.commit()
    finally:
        conn.close()
    _invalidate_site_caches(msg_id)
    schedule_cloud_backup()


def db_delete_all_videos() -> int:
    pending_views.clear()
    conn = _db_conn()
    try:
        cur = conn.execute("DELETE FROM videos")
        conn.execute("DELETE FROM likes")
        conn.commit()
        cnt = cur.rowcount
    finally:
        conn.close()
    _invalidate_site_caches()
    schedule_cloud_backup()
    return cnt


async def flush_views_loop():
    while True:
        await asyncio.sleep(10)
        if not pending_views:
            continue
        batch = list(pending_views.items())
        pending_views.clear()
        try:
            conn = _db_conn()
            try:
                conn.executemany(
                    "UPDATE videos SET views = views + ? WHERE msg_id = ?",
                    [(cnt, mid) for mid, cnt in batch if cnt > 0],
                )
                conn.commit()
            finally:
                conn.close()
            for _, cnt in batch:
                if cnt > 0:
                    feed_cache.clear()
                    break
        except Exception as e:
            log.warning(f"flush_views error: {e}")


def schedule_cloud_backup():
    global _backup_task
    try:
        loop = asyncio.get_running_loop()
    except RuntimeError:
        return
    if _backup_task and not _backup_task.done():
        _backup_task.cancel()
    _backup_task = loop.create_task(_delayed_cloud_backup())


async def _delayed_cloud_backup():
    await asyncio.sleep(8.0)
    await push_cloud_backup()


async def push_cloud_backup():
    if not clients or not STORAGE_CHANNEL_ID:
        return
    try:
        conn = _db_conn()
        try:
            vids = [_row_to_video(r) for r in conn.execute("SELECT * FROM videos ORDER BY created_at DESC LIMIT 2500")]
        finally:
            conn.close()
        cfg = db_get_settings()
        b_mid = int(cfg.get("backup_msg_id") or 0)
        payload = json.dumps({"videos": vids, "settings": cfg}, ensure_ascii=False).encode("utf-8")
        bio = io.BytesIO(payload)
        bio.name = "hub_backup.json"
        _, cli = pick_client()
        if b_mid > 0:
            try:
                await cli.edit_message_media(STORAGE_CHANNEL_ID, b_mid, InputMediaDocument(media=bio, caption=BACKUP_TAG))
                return
            except Exception:
                bio.seek(0)
        sent = await cli.send_document(STORAGE_CHANNEL_ID, document=bio, caption=BACKUP_TAG, disable_notification=True)
        db_save_settings({"backup_msg_id": sent.id}, backup=False)
        try:
            await sent.pin(disable_notification=True)
        except Exception:
            pass
        log.info(f"Cloud backup saved (msg_id={sent.id}, videos={len(vids)})")
    except Exception as e:
        log.warning(f"Cloud backup error: {e}")


async def restore_cloud_backup():
    if not clients or not STORAGE_CHANNEL_ID:
        return
    try:
        _, cli = pick_client()
        chat = await cli.get_chat(STORAGE_CHANNEL_ID)
        pinned = getattr(chat, "pinned_message", None)
        if not pinned or not pinned.document or BACKUP_TAG not in (pinned.caption or ""):
            return
        bio = await cli.download_media(pinned.document.file_id, in_memory=True)
        data = json.loads(bytes(bio.getvalue()).decode("utf-8"))
        vids = data.get("videos") or []
        cfg = data.get("settings") or {}
        cfg["backup_msg_id"] = pinned.id
        db_save_settings(cfg, backup=False)
        conn = _db_conn()
        try:
            for v in vids:
                conn.execute(
                    """INSERT OR IGNORE INTO videos(msg_id, thumb_msg_id, title, tags, duration, file_size, mime_type,
                       has_thumb, parts, views, likes, hot_url, hot_host, hot_expires_at, created_at, status)
                       VALUES(?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                    (
                        int(v["msg_id"]),
                        int(v.get("thumb_msg_id") or v["msg_id"]),
                        str(v.get("title") or f"Video #{v['msg_id']}")[:120],
                        json.dumps(v.get("tags") or ["Latest"], ensure_ascii=False),
                        int(v.get("duration") or 0),
                        int(v.get("file_size") or 0),
                        str(v.get("mime_type") or "video/mp4"),
                        1 if v.get("has_thumb", True) else 0,
                        json.dumps(v.get("parts") or [], ensure_ascii=False),
                        int(v.get("views") or 0),
                        int(v.get("likes") or 0),
                        str(v.get("hot_url") or ""),
                        str(v.get("hot_host") or ""),
                        int(v.get("hot_expires_at") or 0),
                        int(v.get("created_at") or time.time()),
                        str(v.get("status") or "published"),
                    ),
                )
            conn.commit()
        finally:
            conn.close()
        _invalidate_site_caches()
        log.info(f"Restored {len(vids)} videos & settings from Storage Channel backup!")
    except Exception as e:
        log.warning(f"Cloud restore note: {e}")


# ─────────────────────────── Helpers & Auth ───────────────────────────

def verify_token(token: str, exp: int, scope: str) -> bool:
    if exp < int(time.time()):
        return False
    expected = hmac.new(WORKER_SECRET.encode(), f"{scope}:{exp}".encode(), hashlib.sha256).hexdigest()
    return hmac.compare_digest(token, expected)


def sign_token(scope: str, ttl_sec: int = 7200) -> tuple[str, int]:
    exp = int(time.time()) + ttl_sec
    tok = hmac.new(WORKER_SECRET.encode(), f"{scope}:{exp}".encode(), hashlib.sha256).hexdigest()
    return tok, exp


def verify_admin_token(token: str) -> bool:
    if "." not in token:
        return False
    exp_s, sig = token.split(".", 1)
    if not exp_s.isdigit() or int(exp_s) < int(time.time()):
        return False
    expected = hmac.new(ADMIN_PASSWORD.encode(), f"admin:{exp_s}".encode(), hashlib.sha256).hexdigest()
    return hmac.compare_digest(sig, expected)


def make_admin_token() -> str:
    exp_s = str(int(time.time()) + 7 * 86400)
    sig = hmac.new(ADMIN_PASSWORD.encode(), f"admin:{exp_s}".encode(), hashlib.sha256).hexdigest()
    return f"{exp_s}.{sig}"


def get_base_url(request: Request) -> str:
    host = request.headers.get("x-forwarded-host") or request.headers.get("host") or request.url.netloc
    if host:
        proto = "http" if ("localhost" in host or "127.0.0.1" in host) else "https"
        return f"{proto}://{host}".rstrip("/")
    return SELF_PUBLIC_URL


def _parse_direct_links(raw: str) -> list[str]:
    links = []
    for part in re.split(r"[\r\n,\s]+", str(raw or "")):
        u = part.strip()
        if u.startswith("http://") or u.startswith("https://"):
            links.append(u)
    return list(dict.fromkeys(links))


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
        while len(feed_cache) > 20:
            feed_cache.popitem(last=False)
            trimmed += 1
        if trimmed:
            gc.collect()


def _fmt_dur(sec: int) -> str:
    sec = max(0, int(sec or 0))
    h, rem = divmod(sec, 3600)
    m, s = divmod(rem, 60)
    return f"{h}:{m:02d}:{s:02d}" if h > 0 else f"{m}:{s:02d}"


def _get_media(msg: Optional[Message]):
    if not msg:
        return None
    if msg.video:
        return msg.video
    if msg.document:
        if BACKUP_TAG in (msg.caption or ""):
            return None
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
            stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE,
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
        if vcodec in ("hevc", "h265"):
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


# ─────────────────────────── Pyrogram Pool & Streaming ───────────────────────────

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
    except Exception:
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
            if hot_url:
                db_update_video_fields(
                    msg_id,
                    hot_url=hot_url,
                    hot_host=host_name,
                    hot_expires_at=int(time.time()) + exp_sec - 120,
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


# ─────────────────────────── Video Meta & Notification ───────────────────────────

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
        {"msg_id": int(c["msg_id"]), "duration": int(c.get("duration") or 0), "file_size": int(c.get("file_size") or 0)}
        for c in clips
    ]
    return {
        "msg_id": int(first["msg_id"]),
        "thumb_msg_id": int(thumb_clip.get("thumb_msg_id") or thumb_clip["msg_id"]),
        "title": (custom_title or first.get("title") or f"Bundle #{first['msg_id']}")[:120],
        "tags": all_tags[:8],
        "duration": sum(p["duration"] for p in parts),
        "file_size": sum(p["file_size"] for p in parts),
        "mime_type": first.get("mime_type", "video/mp4"),
        "has_thumb": any(bool(c.get("has_thumb")) for c in clips),
        "parts": parts,
        "created_at": int(first.get("created_at") or time.time()),
    }


async def _fetch_thumb_bytes(tmid: int, blur: int = 0) -> Optional[bytes]:
    cache_key = f"{tmid}:{blur}"
    if cache_key in thumb_cache:
        thumb_cache.move_to_end(cache_key)
        return thumb_cache[cache_key]
    idx, cli, msg = await get_cached_message(tmid)
    if not msg or msg.empty:
        return None
    file_id = msg.photo.file_id if msg.photo else None
    if not file_id:
        media = _get_media(msg)
        if media and getattr(media, "thumbs", None):
            file_id = media.thumbs[0].file_id
    if not file_id:
        return None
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
    return final_bytes


def _parse_notify_channels(raw: str) -> list:
    out = []
    for line in str(raw or "").splitlines():
        line = line.strip()
        if not line:
            continue
        ch = line.split("|", 1)[0].strip()
        if re.fullmatch(r"-?\d+", ch):
            out.append(int(ch))
        elif ch:
            out.append(ch)
    return list(dict.fromkeys(out))


async def notify_channels_post(item: dict):
    if not clients:
        return
    cfg = db_get_settings()
    channels = _parse_notify_channels(cfg.get("notify_channels", ""))
    blogger_url = str(cfg.get("blogger_url") or "").strip().rstrip("/")
    if not channels:
        return

    cli = clients[0]
    mid = int(item["msg_id"])
    tmid = int(item.get("thumb_msg_id") or mid)
    title = html.escape(str(item.get("title") or f"Video #{mid}"))
    dur_s = _fmt_dur(int(item.get("duration") or 0))
    tags_s = " ".join(f"#{html.escape(str(t))}" for t in (item.get("tags") or ["Latest"])[:6] if t)
    blur = 1 if cfg.get("notify_blur_thumb") else 0

    watch_url = ""
    if blogger_url.startswith("http"):
        sep = "&" if "?" in blogger_url else "?"
        watch_url = f"{blogger_url}{sep}v={mid}"
    elif SELF_PUBLIC_URL:
        watch_url = f"{SELF_PUBLIC_URL}/?v={mid}"

    kb = InlineKeyboardMarkup([[InlineKeyboardButton("▶️ এখনই দেখুন (Watch Video)", url=watch_url)]]) if watch_url else None
    caption = (
        f"🔥 <b>{title}</b>\n\n"
        f"⏱️ <b>সময়:</b> {dur_s}  •  🎬 <b>Online Stream</b>\n"
        f"🏷️ {tags_s}\n\n"
        f"👇 <i>ওয়েবসাইটে দেখতে নিচের বাটনে ক্লিক করুন</i>"
    )

    thumb_bytes = None
    if item.get("has_thumb", True) or tmid != mid:
        try:
            thumb_bytes = await _fetch_thumb_bytes(tmid, blur=blur)
        except Exception:
            pass

    for ch in channels:
        try:
            if thumb_bytes:
                bio = io.BytesIO(thumb_bytes)
                bio.name = f"thumb_{tmid}.jpg"
                await cli.send_photo(ch, photo=bio, caption=caption, parse_mode=enums.ParseMode.HTML, reply_markup=kb)
            else:
                await cli.send_message(ch, text=caption, parse_mode=enums.ParseMode.HTML, reply_markup=kb)
            await asyncio.sleep(0.35)
        except FloodWait as fw:
            await asyncio.sleep(fw.value + 1)
        except Exception as e:
            log.warning(f"Notify channel {ch} failed: {e}")


# ─────────────────────────── Interactive Draft Preview ───────────────────────────

def _draft_kb(mid: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [
            InlineKeyboardButton("✏️ টাইটেল বদলান", callback_data=f"drf_title:{mid}"),
            InlineKeyboardButton("🏷️ ট্যাগ দিন", callback_data=f"drf_tags:{mid}"),
        ],
        [InlineKeyboardButton("🖼️ কাস্টম থাম্বনেইল দিন", callback_data=f"drf_thumb:{mid}")],
        [InlineKeyboardButton("✅ ওয়েবসাইট ও চ্যানেলে পাবলিশ করুন", callback_data=f"drf_pub:{mid}")],
        [InlineKeyboardButton("🗑️ বাতিল ও ডিলিট", callback_data=f"drf_del:{mid}")],
    ])


def _draft_caption(item: dict) -> str:
    tags_s = ", ".join(item.get("tags") or ["Latest"])
    parts_n = len(item.get("parts") or [])
    part_line = f"\n🎞️ <b>মোট ক্লিপ:</b> {parts_n} টি" if parts_n > 1 else ""
    return (
        f"📝 <b>ড্রাফট প্রিভিউ (পাবলিশের আগে চেক করুন)</b>\n\n"
        f"🎬 <b>Title:</b> {html.escape(item['title'])}\n"
        f"🏷️ <b>Tags:</b> {html.escape(tags_s)}\n"
        f"⏱️ <b>Duration:</b> {_fmt_dur(item.get('duration', 0))}{part_line}\n"
        f"🆔 <b>Msg ID:</b> <code>{item['msg_id']}</code>"
    )


async def send_draft_preview(cli: Client, chat_id: int, item: dict):
    tmid = int(item.get("thumb_msg_id") or item["msg_id"])
    cap = _draft_caption(item)
    kb = _draft_kb(int(item["msg_id"]))
    thumb_bytes = None
    try:
        thumb_bytes = await _fetch_thumb_bytes(tmid, blur=0)
    except Exception:
        pass
    if thumb_bytes:
        try:
            bio = io.BytesIO(thumb_bytes)
            bio.name = f"prev_{tmid}.jpg"
            await cli.send_photo(chat_id, photo=bio, caption=cap, parse_mode=enums.ParseMode.HTML, reply_markup=kb)
            return
        except Exception:
            pass
    await cli.send_message(chat_id, text=cap, parse_mode=enums.ParseMode.HTML, reply_markup=kb)


async def publish_or_draft_items(items: list[dict], notify_chat_id: int = 0):
    if not items:
        return
    cfg = db_get_settings()
    auto_pub = bool(cfg.get("auto_publish", False))
    cli = clients[0] if clients else None
    target_admin = (
        notify_chat_id
        or (next(iter(ADMIN_IDS), 0) if ADMIN_IDS else 0)
        or int(cfg.get("last_admin_chat_id") or 0)
    )

    for it in items:
        if auto_pub or not target_admin or not cli:
            db_upsert_video(it, status="published")
            asyncio.create_task(notify_channels_post(it))
            log.info(f"Auto-published msg_id={it['msg_id']} (auto_pub={auto_pub})")
        else:
            db_upsert_video(it, status="draft")
            try:
                await send_draft_preview(cli, target_admin, it)
                log.info(f"Draft preview sent for msg_id={it['msg_id']} to admin={target_admin}")
            except Exception as e:
                log.warning(f"Draft preview error (kept as draft in /admin): {e}")


# ─────────────────────────── DM Queue, Album & Bundle ───────────────────────────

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


async def _remux_and_store_in_channel(cli: Client, src_msg: Message) -> Optional[Message]:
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
    except Exception:
        return None
    finally:
        for p in (in_path, out_path, thumb_path):
            if os.path.exists(p):
                try:
                    os.remove(p)
                except Exception:
                    pass


def _bundle_kb(cnt: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton(f"✅ ১টি পোস্ট হিসেবে সেভ করুন ({cnt} ক্লিপ)", callback_data="bnd_save")],
        [InlineKeyboardButton("❌ বাতিল করুন", callback_data="bnd_cancel")],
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
    kb = _bundle_kb(len(clips)) if clips else InlineKeyboardMarkup([[InlineKeyboardButton("❌ বাতিল করুন", callback_data="bnd_cancel")]])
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


async def _flush_album_later(buf_key: tuple, chat_id: int = 0):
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
        await publish_or_draft_items(clips, notify_chat_id=chat_id)
    else:
        bundled = merge_clips_to_bundle(clips)
        await publish_or_draft_items([bundled], notify_chat_id=chat_id)


async def dm_upload_worker():
    while True:
        try:
            first_job = await dm_copy_queue.get()
            await asyncio.sleep(0.35)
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
                            f"⏳ <b>{trk['total']}টি ভিডিও প্রসেস হচ্ছে...</b>",
                            parse_mode=enums.ParseMode.HTML,
                        )
                    except Exception:
                        pass

                try:
                    src_media = _get_media(src_msg)
                    copied = None
                    if _is_mkv_media(src_media) and FFMPEG_BIN and AUTO_REMUX_MKV:
                        copied = await _remux_and_store_in_channel(cli, src_msg)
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
                                asyncio.create_task(_flush_album_later(bkey, chat_id=src_msg.chat.id))
                            album_buffers[bkey]["clips"].append(meta)
                            album_buffers[bkey]["last_ts"] = time.time()
                            if trk:
                                trk["album_count"] = trk.get("album_count", 0) + 1
                        else:
                            if trk:
                                trk["single_metas"].append(meta)
                            else:
                                await publish_or_draft_items([meta], notify_chat_id=src_msg.chat.id)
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
                                f"⏳ <b>ভিডিও প্রসেসিং চলছে...</b>\n📦 সম্পন্ন: <b>{processed} / {trk['total']}</b> টি",
                                parse_mode=enums.ParseMode.HTML,
                            )
                            trk["last_edit"] = time.time()
                        except Exception:
                            pass

                total_cur = trk["total"] if trk else 1
                await asyncio.sleep(1.0 if total_cur > 4 else 0.3)

            if dm_copy_queue.empty():
                await asyncio.sleep(0.5)
                for uid_k, trk in list(dm_trackers.items()):
                    if queued_per_uid.get(uid_k, 0) == 0 and (trk["done"] + trk["failed"]) >= trk["total"]:
                        dm_trackers.pop(uid_k, None)
                        metas = trk.get("single_metas") or []
                        chat_id = trk["last_msg"].chat.id if trk.get("last_msg") else 0
                        if metas:
                            await publish_or_draft_items(metas, notify_chat_id=chat_id)
                        if trk["status_msg"] is not None:
                            try:
                                await trk["status_msg"].edit_text(
                                    f"✅ <b>সম্পন্ন হয়েছে:</b> {trk['done']} টি ভিডিও",
                                    parse_mode=enums.ParseMode.HTML,
                                )
                            except Exception:
                                pass
        except Exception as e:
            log.error(f"dm_upload_worker error: {e}")
            await asyncio.sleep(1.5)


# ─────────────────────────── Pyrogram Handlers ───────────────────────────

def _bot_admin_text_and_kb() -> tuple[str, InlineKeyboardMarkup]:
    cfg = db_get_settings()
    conn = _db_conn()
    try:
        pub_cnt = conn.execute("SELECT COUNT(*) FROM videos WHERE status='published'").fetchone()[0]
        drf_cnt = conn.execute("SELECT COUNT(*) FROM videos WHERE status='draft'").fetchone()[0]
    finally:
        conn.close()
    ff_status = "✅ Active" if FFMPEG_BIN else "❌ Not Installed"
    auto_pub = bool(cfg.get("auto_publish", False))
    mode_map = {
        "every_click": "🔁 প্রতি ক্লিকে Direct Link",
        "ad_unlock": "🎬 প্রতি আলাদা ভিডিওতে Direct Link",
        "direct_play": "▶️ সব ফ্রি প্লে",
    }
    umode = mode_map.get(str(cfg.get("unlock_mode") or "every_click"), "🔁 প্রতি ক্লিকে Direct Link")
    admin_url = f"{SELF_PUBLIC_URL}/admin" if SELF_PUBLIC_URL else "আপনার_সার্ভার_URL/admin"
    b_url = cfg.get("blogger_url") or "সেট করা নেই (/admin থেকে দিন)"
    dl_cnt = len(_parse_direct_links(cfg.get("direct_links", "")))

    txt = (
        f"✅ <b>Stream Hub <code>{html.escape(WORKER_ID)}</code> চালু আছে</b>\n"
        f"🤖 Bots: <b>{len(clients)}</b> | 🎬 লাইভ: <b>{pub_cnt}</b> | 📝 ড্রাফট: <b>{drf_cnt}</b>\n"
        f"💾 RAM: <b>{get_ram_mb()} MB</b> | 🎞️ MKV→MP4: {ff_status}\n"
        f"🔒 <b>প্লে মোড:</b> {umode} ({dl_cnt}টি Direct Link)\n"
        f"🌐 <b>Blogger:</b> <code>{html.escape(str(b_url))}</code>\n\n"
        f"⚙️ <b>Web Admin Panel:</b> {html.escape(admin_url)}\n"
        f"🔑 <b>পাসওয়ার্ড:</b> <code>WORKER_SECRET</code> বা <code>ADMIN_PASSWORD</code>\n\n"
        f"📦 একসাথে কয়েকটি ছোট ক্লিপ ১ পোস্ট করতে লিখুন: <code>/bundle</code>"
    )
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton(
            f"{'🟢 Auto-Publish: ON (সরাসরি পোস্ট)' if auto_pub else '📝 Auto-Publish: OFF (আগে জিজ্ঞেস করবে)'}",
            callback_data="adm_toggle_autopub",
        )],
    ])
    return txt, kb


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
                for _ in range(20):
                    if copy_in_progress <= 0:
                        break
                    await asyncio.sleep(0.25)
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
                        asyncio.create_task(_flush_album_later(bkey, chat_id=0))
                    album_buffers[bkey]["clips"].append(meta)
                    album_buffers[bkey]["last_ts"] = time.time()
                else:
                    await publish_or_draft_items([meta], notify_chat_id=0)

            @cli.on_message(filters.command(["bundle"]) & filters.private)
            async def cmd_bundle(client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                _remember_admin_chat(message.chat.id)
                parts = (message.text or "").split(maxsplit=1)
                custom_title = parts[1].strip()[:120] if len(parts) > 1 else ""
                bundle_sessions[uid] = {
                    "active": True, "title": custom_title, "clips": [],
                    "chat_id": message.chat.id, "status_msg": None,
                }
                await _update_bundle_status(client, uid)

            @cli.on_message(filters.command(["donebundle"]) & filters.private)
            async def cmd_done_bundle(_client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                _remember_admin_chat(message.chat.id)
                sess = bundle_sessions.get(uid)
                if not sess or not sess["clips"]:
                    await message.reply_text("⚠️ বান্ডেলে এখনো কোনো ভিডিও দেওয়া হয়নি!")
                    return
                clips = sess["clips"]
                bundled = merge_clips_to_bundle(clips, sess.get("title", ""))
                bundle_sessions.pop(uid, None)
                await publish_or_draft_items([bundled], notify_chat_id=message.chat.id)

            @cli.on_callback_query(filters.regex(r"^(bnd_|drf_|adm_)"))
            async def cb_actions(client: Client, call: CallbackQuery):
                uid = call.from_user.id if call.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    await call.answer("Admin only", show_alert=True)
                    return
                data = call.data or ""

                if data == "adm_toggle_autopub":
                    cur = bool(db_get_settings().get("auto_publish", False))
                    db_save_settings({"auto_publish": not cur})
                    txt, kb = _bot_admin_text_and_kb()
                    try:
                        await call.message.edit_text(txt, parse_mode=enums.ParseMode.HTML, reply_markup=kb)
                    except Exception:
                        pass
                    await call.answer("✅ আপডেট হয়েছে!")
                    return

                if data == "bnd_cancel":
                    bundle_sessions.pop(uid, None)
                    await call.message.edit_text("🗑️ বান্ডেল মোড বাতিল করা হয়েছে।")
                    await call.answer("বাতিল হয়েছে")
                    return
                if data == "bnd_save":
                    sess = bundle_sessions.get(uid)
                    if not sess or not sess["clips"]:
                        await call.answer("⚠️ অন্তত ১টি ভিডিও পাঠান!", show_alert=True)
                        return
                    clips = sess["clips"]
                    bundled = merge_clips_to_bundle(clips, sess.get("title", ""))
                    bundle_sessions.pop(uid, None)
                    try:
                        await call.message.delete()
                    except Exception:
                        pass
                    await publish_or_draft_items([bundled], notify_chat_id=call.message.chat.id)
                    await call.answer("✅ রেডি!")
                    return

                act, mid_s = data.split(":", 1)
                mid = int(mid_s)
                vdoc = db_get_video(mid, use_cache=False)
                if not vdoc:
                    await call.answer("ভিডিওটি পাওয়া যায়নি!", show_alert=True)
                    return

                if act == "drf_title":
                    pending_admin_input[uid] = {"action": "title", "msg_id": mid, "preview_msg": call.message}
                    await call.message.reply_text("✏️ নতুন **টাইটেল** লিখে পাঠান:")
                    await call.answer()
                elif act == "drf_tags":
                    pending_admin_input[uid] = {"action": "tags", "msg_id": mid, "preview_msg": call.message}
                    await call.message.reply_text("🏷️ ট্যাগগুলো কমা দিয়ে লিখুন (যেমন: `Desi, Viral, Hot`):")
                    await call.answer()
                elif act == "drf_thumb":
                    pending_admin_input[uid] = {"action": "thumb", "msg_id": mid, "preview_msg": call.message}
                    await call.message.reply_text("🖼️ কাস্টম থাম্বনেইলের জন্য এখনই একটি **ছবি (Photo)** পাঠান:")
                    await call.answer()
                elif act == "drf_del":
                    db_delete_video(mid)
                    try:
                        await call.message.delete()
                    except Exception:
                        pass
                    await call.answer("🗑️ বাতিল করা হয়েছে!")
                elif act == "drf_pub":
                    db_update_video_fields(mid, status="published", created_at=int(time.time()))
                    vdoc = db_get_video(mid, use_cache=False) or vdoc
                    asyncio.create_task(notify_channels_post(vdoc))
                    cfg = db_get_settings()
                    b_url = str(cfg.get("blogger_url") or "").strip().rstrip("/")
                    live_link = f"{b_url}?v={mid}" if b_url.startswith("http") else ""
                    link_line = f"\n🔗 <a href='{html.escape(live_link)}'>ওয়েবসাইটে দেখুন</a>" if live_link else ""
                    done_txt = f"✅ <b>পাবলিশ সম্পন্ন!</b>\n🎬 {html.escape(vdoc['title'])}{link_line}"
                    try:
                        if call.message.photo:
                            await call.message.edit_caption(done_txt, parse_mode=enums.ParseMode.HTML)
                        else:
                            await call.message.edit_text(done_txt, parse_mode=enums.ParseMode.HTML)
                    except Exception:
                        pass
                    await call.answer("🚀 পাবলিশ হয়েছে!")

            @cli.on_message(filters.private & filters.photo)
            async def on_private_admin_photo(client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                pend = pending_admin_input.get(uid)
                if not pend or pend.get("action") != "thumb":
                    return
                pending_admin_input.pop(uid, None)
                mid = int(pend["msg_id"])
                try:
                    bio = await client.download_media(message.photo.file_id, in_memory=True)
                    img = Image.open(io.BytesIO(bytes(bio.getvalue()))).convert("RGB")
                    img.thumbnail((1280, 720), Image.Resampling.LANCZOS)
                    out = io.BytesIO()
                    img.save(out, format="JPEG", quality=85, optimize=True)
                    up_bio = io.BytesIO(out.getvalue())
                    up_bio.name = f"thumb_{mid}.jpg"
                    sent = await client.send_photo(STORAGE_CHANNEL_ID, photo=up_bio, caption=f"🖼️ Custom Thumb for #{mid}")
                    db_update_video_fields(mid, thumb_msg_id=sent.id, has_thumb=True)
                    vdoc = db_get_video(mid, use_cache=False)
                    try:
                        await pend["preview_msg"].delete()
                    except Exception:
                        pass
                    if vdoc:
                        await send_draft_preview(client, message.chat.id, vdoc)
                except Exception as e:
                    await message.reply_text(f"⚠️ থাম্বনেইল আপলোড ব্যর্থ: {e}")

            @cli.on_message(filters.private & (filters.video | filters.document))
            async def on_private_admin_video(client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                if not _get_media(message):
                    return
                _remember_admin_chat(message.chat.id)

                is_bundle = uid in bundle_sessions
                if not is_bundle:
                    trk = dm_trackers.get(uid)
                    if trk is None:
                        trk = {
                            "total": 0, "done": 0, "failed": 0, "album_count": 0,
                            "single_metas": [], "status_msg": None, "last_msg": message,
                            "last_ts": time.time(), "last_edit": 0.0,
                        }
                        dm_trackers[uid] = trk
                    trk["total"] += 1
                    trk["last_ts"] = time.time()
                    trk["last_msg"] = message

                queued_per_uid[uid] = queued_per_uid.get(uid, 0) + 1
                dm_copy_queue.put_nowait({"uid": uid, "src_msg": message, "cli": client, "is_bundle": is_bundle})

            @cli.on_message(filters.private & filters.text & ~filters.command(["start", "status", "admin", "bundle", "donebundle"]))
            async def on_private_text(client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                txt = (message.text or "").strip()
                if not txt:
                    return

                pend = pending_admin_input.pop(uid, None)
                if pend:
                    mid = int(pend["msg_id"])
                    if pend["action"] == "title":
                        db_update_video_fields(mid, title=txt[:120])
                    elif pend["action"] == "tags":
                        tags = [t.strip().lstrip("#").capitalize() for t in txt.split(",") if t.strip()]
                        db_update_video_fields(mid, tags=tags[:8] or ["Latest"])
                    vdoc = db_get_video(mid, use_cache=False)
                    pm = pend.get("preview_msg")
                    if vdoc and pm:
                        cap = _draft_caption(vdoc)
                        kb = _draft_kb(mid)
                        try:
                            if pm.photo:
                                await pm.edit_caption(cap, parse_mode=enums.ParseMode.HTML, reply_markup=kb)
                            else:
                                await pm.edit_text(cap, parse_mode=enums.ParseMode.HTML, reply_markup=kb)
                        except Exception:
                            await send_draft_preview(client, message.chat.id, vdoc)
                    await message.reply_text("✅ আপডেট হয়েছে!")
                    return

                if uid in bundle_sessions:
                    bundle_sessions[uid]["title"] = txt[:120]
                    await _update_bundle_status(client, uid)

            @cli.on_message(filters.command(["start", "status", "admin"]) & filters.private)
            async def cmd_status(_client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    await message.reply_text("🎬 এই বটটি শুধুমাত্র ভিডিও স্ট্রিমিংয়ের জন্য ব্যবহৃত হয়।")
                    return
                _remember_admin_chat(message.chat.id)
                txt, kb = _bot_admin_text_and_kb()
                await message.reply_text(txt, parse_mode=enums.ParseMode.HTML, reply_markup=kb)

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
                await start_clients()
        except Exception as e:
            log.error(f"Watchdog error: {e}")


async def mutual_keep_alive_loop():
    await asyncio.sleep(25)
    while True:
        if SELF_PUBLIC_URL:
            try:
                async with httpx.AsyncClient(timeout=10) as hc:
                    await hc.get(f"{SELF_PUBLIC_URL}/health")
            except Exception:
                pass
        await asyncio.sleep(180)


@asynccontextmanager
async def lifespan(_app: FastAPI):
    global _dm_worker_task, _watchdog_task, _keepalive_task, _views_flush_task
    init_db()
    if not API_ID or not API_HASH or not BOT_TOKENS or not STORAGE_CHANNEL_ID:
        log.error("Missing required ENV: API_ID, API_HASH, BOT_TOKENS, STORAGE_CHANNEL_ID")
    else:
        await start_clients()
        await restore_cloud_backup()
    if _dm_worker_task is None or _dm_worker_task.done():
        _dm_worker_task = asyncio.create_task(dm_upload_worker())
    if _watchdog_task is None or _watchdog_task.done():
        _watchdog_task = asyncio.create_task(watchdog_loop())
    if _keepalive_task is None or _keepalive_task.done():
        _keepalive_task = asyncio.create_task(mutual_keep_alive_loop())
    if _views_flush_task is None or _views_flush_task.done():
        _views_flush_task = asyncio.create_task(flush_views_loop())
    yield
    for t in (_dm_worker_task, _watchdog_task, _keepalive_task, _views_flush_task, _backup_task):
        if t and not t.done():
            t.cancel()
    await stop_clients()


app = FastAPI(title="Koyeb Standalone Stream Hub", lifespan=lifespan)
app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["GET", "HEAD", "POST", "OPTIONS"],
    allow_headers=["*"],
    expose_headers=["Content-Range", "Accept-Ranges", "Content-Length", "ETag"],
)


# ─────────────────────────── Health & Public Site API ───────────────────────────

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
        "cached_feeds": len(feed_cache),
        "ffmpeg": bool(FFMPEG_BIN),
        "ram_mb": get_ram_mb(),
        "uptime_sec": int(time.time() - start_time),
    }


@app.get("/p/thumb/{thumb_msg_id}")
async def public_thumb(request: Request, thumb_msg_id: int, blur: int = Query(0)):
    etag = f'"pub-{thumb_msg_id}-{blur}"'
    if request.headers.get("if-none-match") == etag:
        return Response(status_code=304, headers={"Cache-Control": "public, max-age=86400", "ETag": etag})
    try:
        data = await _fetch_thumb_bytes(thumb_msg_id, blur=1 if blur == 1 else 0)
        if not data:
            raise HTTPException(404, "No thumbnail")
        return Response(content=data, media_type="image/jpeg", headers={"Cache-Control": "public, max-age=86400", "ETag": etag})
    except FloodWait:
        raise HTTPException(429, "Retry")
    except HTTPException:
        raise
    except Exception:
        raise HTTPException(404, "Thumbnail unavailable")


@app.get("/thumb/{thumb_msg_id}")
async def signed_thumb(request: Request, thumb_msg_id: int, token: str = Query(...), exp: int = Query(...), blur: int = Query(1)):
    if not verify_token(token, exp, f"thumb:{thumb_msg_id}:{blur}"):
        raise HTTPException(403, "Invalid/Expired token")
    return await public_thumb(request, thumb_msg_id, blur=blur)


@app.get("/api/site/feed")
async def site_feed(
    request: Request,
    tag: str = Query("All"),
    q: str = Query(""),
    offset: int = Query(0, ge=0),
    limit: int = Query(12, ge=1, le=30),
    focus_id: int = Query(0, ge=0),
):
    base_url = get_base_url(request)
    q_norm = q.strip().lower()
    cache_key = (base_url, tag, q_norm, offset, limit, focus_id)
    now = time.time()
    cached = feed_cache.get(cache_key)
    if cached and (now - cached[0]) < 10.0:
        feed_cache.move_to_end(cache_key)
        return cached[1]

    cfg = db_get_settings()
    conn = _db_conn()
    try:
        where = ["status='published'"]
        params: list[Any] = []
        if q_norm:
            where.append("LOWER(title) LIKE ?")
            params.append(f"%{q_norm}%")
        if tag and tag not in ("All", "Latest", "Trending", "Saved"):
            where.append("tags LIKE ?")
            params.append(f'%"{tag}"%')

        order_by = "likes DESC, views DESC, created_at DESC" if tag == "Trending" else "created_at DESC"
        sql = f"SELECT * FROM videos WHERE {' AND '.join(where)} ORDER BY {order_by} LIMIT ? OFFSET ?"
        rows = conn.execute(sql, (*params, limit + 1, offset)).fetchall()
        has_more = len(rows) > limit
        rows = rows[:limit]

        focus_row = None
        if focus_id > 0 and offset == 0:
            focus_row = conn.execute("SELECT * FROM videos WHERE msg_id=? AND status='published'", (focus_id,)).fetchone()

        spotlight_rows = []
        if offset == 0 and tag == "All" and not q_norm:
            spotlight_rows = conn.execute(
                "SELECT * FROM videos WHERE status='published' ORDER BY views DESC, likes DESC, created_at DESC LIMIT 3"
            ).fetchall()

        tags_set = ["All", "Latest", "Trending", "Saved"]
        for r in conn.execute("SELECT tags FROM videos WHERE status='published' ORDER BY created_at DESC LIMIT 120"):
            for t in json.loads(r["tags"] or "[]"):
                if t and t not in tags_set and len(tags_set) < 16:
                    tags_set.append(t)
    finally:
        conn.close()

    now_ts = int(now)

    def ser(row: sqlite3.Row) -> dict:
        v = _row_to_video(row)
        tmid = int(v.get("thumb_msg_id") or v["msg_id"])
        is_hot = bool(v.get("hot_url") and int(v.get("hot_expires_at") or 0) > now_ts + 60)
        return {
            "msg_id": v["msg_id"],
            "title": v["title"],
            "tags": v["tags"],
            "duration": v["duration"],
            "views": v["views"] + pending_views.get(v["msg_id"], 0),
            "likes": v["likes"],
            "thumb_url": f"{base_url}/p/thumb/{tmid}?blur=0" if (v["has_thumb"] or tmid != v["msg_id"]) else "",
            "is_hot_cached": is_hot,
            "parts_count": len(v["parts"]) if v["parts"] else 1,
        }

    direct_list = _parse_direct_links(cfg.get("direct_links", ""))
    raw_mode = str(cfg.get("unlock_mode") or "every_click")
    if raw_mode == "every_click":
        site_unlock_mode = "ad_unlock"
        site_unlock_hours = 0
    elif raw_mode == "ad_unlock":
        site_unlock_mode = "ad_unlock"
        site_unlock_hours = max(1, int(cfg.get("unlock_hours") or 1))
    else:
        site_unlock_mode = "direct_play"
        site_unlock_hours = 0

    res = {
        "ok": True,
        "site_title": cfg.get("site_title") or "VIP Stream Hub",
        "enable_age_gate": bool(cfg.get("enable_age_gate", True)),
        "age_gate_text": cfg.get("age_gate_text") or "",
        "unlock_mode": site_unlock_mode,
        "ad_timer": max(2, int(cfg.get("ad_timer") or 5)),
        "unlock_hours": site_unlock_hours,
        "banner_ad_code": cfg.get("banner_ad_code") or "",
        "native_ad_code": cfg.get("native_ad_code") or "",
        "popunder_ad_code": cfg.get("popunder_ad_code") or "",
        "direct_links": direct_list,
        "ad_every_n": max(1, int(cfg.get("ad_every_n") or 4)),
        "tags": tags_set,
        "focus_item": ser(focus_row) if focus_row else None,
        "spotlight": [ser(r) for r in spotlight_rows],
        "items": [ser(r) for r in rows],
        "has_more": has_more,
    }
    feed_cache[cache_key] = (now, res)
    while len(feed_cache) > 100:
        feed_cache.popitem(last=False)
    return res


@app.get("/api/site/play/{msg_id}")
async def site_play(request: Request, msg_id: int, prefetch: int = Query(0)):
    vdoc = db_get_video(msg_id, use_cache=True)
    if not vdoc or vdoc.get("status") != "published":
        raise HTTPException(404, "Video not found")
    cfg = db_get_settings()
    base_url = get_base_url(request)
    now_ts = int(time.time())
    raw_parts = vdoc.get("parts") or []
    is_multi = isinstance(raw_parts, list) and len(raw_parts) > 1

    hot_url = str(vdoc.get("hot_url") or "")
    hot_exp = int(vdoc.get("hot_expires_at") or 0)
    hot_valid = bool((not is_multi) and hot_url.startswith("http") and hot_exp > now_ts + 60)

    parts_out = []
    if is_multi:
        for p in raw_parts:
            p_mid = int(p.get("msg_id") or 0)
            if p_mid <= 0:
                continue
            tok, exp = sign_token(f"stream:{p_mid}", ttl_sec=7200)
            u = f"{base_url}/stream/{p_mid}?token={tok}&exp={exp}"
            parts_out.append({"msg_id": p_mid, "duration": int(p.get("duration") or 0), "stream_url": u, "fallback_url": u})
    if not parts_out:
        tok, exp = sign_token(f"stream:{msg_id}", ttl_sec=7200)
        k_url = f"{base_url}/stream/{msg_id}?token={tok}&exp={exp}"
        parts_out = [{
            "msg_id": msg_id,
            "duration": int(vdoc.get("duration") or 0),
            "stream_url": hot_url if hot_valid else k_url,
            "fallback_url": k_url,
        }]

    if not hot_valid:
        for p in parts_out[:2]:
            asyncio.create_task(prefetch_chunk(p["msg_id"], 0))

    if prefetch == 0:
        pending_views[msg_id] = pending_views.get(msg_id, 0) + 1
        new_views = int(vdoc.get("views", 0)) + pending_views[msg_id]
        max_mb = max(10, int(cfg.get("hot_max_mb") or 150))
        if (
            not is_multi
            and not hot_valid
            and cfg.get("enable_hot_cache", True)
            and new_views >= max(1, int(cfg.get("hot_views_threshold") or 2))
            and int(vdoc.get("file_size", 0)) <= max_mb * 1024 * 1024
            and (time.time() - _hot_attempt_ts.get(msg_id, 0)) > 600
        ):
            _hot_attempt_ts[msg_id] = time.time()
            asyncio.create_task(_hot_upload_task(msg_id, int(cfg.get("hot_ttl_hours") or 72), max_mb))

    return {
        "ok": True,
        "stream_url": parts_out[0]["stream_url"],
        "fallback_url": parts_out[0]["fallback_url"],
        "parts": parts_out,
        "source": vdoc.get("hot_host", "Hot") if hot_valid else "Direct",
    }


@app.post("/api/site/like/{msg_id}")
async def site_like(msg_id: int, request: Request):
    body = await request.json()
    vid = str(body.get("visitor_id") or "anon")[:64]
    conn = _db_conn()
    try:
        ex = conn.execute("SELECT 1 FROM likes WHERE msg_id=? AND visitor_id=?", (msg_id, vid)).fetchone()
        if ex:
            conn.execute("DELETE FROM likes WHERE msg_id=? AND visitor_id=?", (msg_id, vid))
            conn.execute("UPDATE videos SET likes = MAX(0, likes - 1) WHERE msg_id=?", (msg_id,))
            liked = False
        else:
            conn.execute("INSERT INTO likes(msg_id, visitor_id) VALUES(?, ?)", (msg_id, vid))
            conn.execute("UPDATE videos SET likes = likes + 1 WHERE msg_id=?", (msg_id,))
            liked = True
        conn.commit()
        likes_n = conn.execute("SELECT likes FROM videos WHERE msg_id=?", (msg_id,)).fetchone()
        _invalidate_site_caches(msg_id)
        return {"ok": True, "liked": liked, "likes": int(likes_n["likes"]) if likes_n else 0}
    finally:
        conn.close()


@app.post("/api/site/hot-failed/{msg_id}")
async def site_hot_failed(msg_id: int):
    vdoc = db_get_video(msg_id, use_cache=True)
    if vdoc and vdoc.get("hot_url"):
        db_update_video_fields(msg_id, hot_url="", hot_host="", hot_expires_at=0)
    return {"ok": True}


# ─────────────────────────── Core Video Streaming ───────────────────────────

@app.api_route("/stream/{msg_id}", methods=["GET", "HEAD"])
async def stream_video(request: Request, msg_id: int, token: str = Query(...), exp: int = Query(...)):
    if not verify_token(token, exp, f"stream:{msg_id}"):
        raise HTTPException(status_code=403, detail="Stream token expired")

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
                        _release_event((msg_id, cur))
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


# ─────────────────────────── Built-in Web Admin Panel ───────────────────────────

def _require_admin(x_admin_token: str = Header("")):
    if not verify_admin_token(x_admin_token):
        raise HTTPException(401, "Unauthorized")


@app.post("/api/admin/login")
async def api_admin_login(request: Request):
    body = await request.json()
    pwd = str(body.get("password") or "")
    if not hmac.compare_digest(pwd, ADMIN_PASSWORD):
        raise HTTPException(403, "পাসওয়ার্ড ভুল হয়েছে!")
    return {"ok": True, "token": make_admin_token()}


@app.get("/api/admin/state")
async def api_admin_state(x_admin_token: str = Header("")):
    _require_admin(x_admin_token)
    cfg = db_get_settings()
    conn = _db_conn()
    try:
        vids = [_row_to_video(r) for r in conn.execute("SELECT * FROM videos ORDER BY created_at DESC LIMIT 300")]
    finally:
        conn.close()
    return {
        "ok": True,
        "settings": cfg,
        "videos": vids,
        "direct_links_count": len(_parse_direct_links(cfg.get("direct_links", ""))),
        "health": {
            "bots_connected": sum(1 for c in clients if getattr(c, "is_connected", False)),
            "bots_total": len(clients),
            "ram_mb": get_ram_mb(),
            "ffmpeg": bool(FFMPEG_BIN),
            "active_streams": sum(client_loads.values()),
        },
    }


@app.post("/api/admin/settings")
async def api_admin_settings(request: Request, x_admin_token: str = Header("")):
    _require_admin(x_admin_token)
    body = await request.json()
    db_save_settings(body)
    return {"ok": True}


@app.post("/api/admin/video/{msg_id}/edit")
async def api_admin_edit(msg_id: int, request: Request, x_admin_token: str = Header("")):
    _require_admin(x_admin_token)
    body = await request.json()
    upd: dict[str, Any] = {}
    if "title" in body and str(body["title"]).strip():
        upd["title"] = str(body["title"]).strip()[:120]
    if "tags" in body:
        tags = [t.strip().lstrip("#").capitalize() for t in str(body["tags"]).split(",") if t.strip()]
        upd["tags"] = tags[:8] or ["Latest"]
    if "status" in body and body["status"] in ("published", "draft"):
        upd["status"] = body["status"]
    db_update_video_fields(msg_id, **upd)
    if upd.get("status") == "published":
        vdoc = db_get_video(msg_id, use_cache=False)
        if vdoc:
            asyncio.create_task(notify_channels_post(vdoc))
    return {"ok": True}


@app.post("/api/admin/video/{msg_id}/thumb")
async def api_admin_thumb(msg_id: int, request: Request, x_admin_token: str = Header("")):
    _require_admin(x_admin_token)
    body = await request.json()
    photo_b64 = str(body.get("photo_base64") or "")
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
    db_update_video_fields(msg_id, thumb_msg_id=sent.id, has_thumb=True)
    return {"ok": True, "thumb_msg_id": sent.id}


@app.post("/api/admin/video/{msg_id}/delete")
async def api_admin_del(msg_id: int, x_admin_token: str = Header("")):
    _require_admin(x_admin_token)
    db_delete_video(msg_id)
    return {"ok": True}


@app.post("/api/admin/delete-all")
async def api_admin_del_all(x_admin_token: str = Header("")):
    _require_admin(x_admin_token)
    cnt = db_delete_all_videos()
    return {"ok": True, "deleted": cnt}


@app.post("/api/admin/action")
async def api_admin_action(request: Request, x_admin_token: str = Header("")):
    _require_admin(x_admin_token)
    body = await request.json()
    act = body.get("action")
    if act == "soft-reset":
        await start_clients()
        return {"ok": True}
    if act == "hard-restart":
        asyncio.get_event_loop().call_later(0.4, lambda: os._exit(1))
        return {"ok": True}
    if act == "backup":
        await push_cloud_backup()
        return {"ok": True}
    if act == "backfill":
        s_id = int(body.get("start_id") or 1)
        e_id = int(body.get("end_id") or 150)
        if e_id < s_id or (e_id - s_id) > 600:
            raise HTTPException(400, "একবারে সর্বোচ্চ ৬০০ মেসেজ সিঙ্ক করা যায়")
        async with sync_lock:
            _, cli = pick_client()
            synced = 0
            cur = s_id
            while cur <= e_id:
                chunk_end = min(e_id, cur + 99)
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
                            db_upsert_video(meta, status="published", backup=False)
                            synced += 1
                cur = chunk_end + 1
                if cur <= e_id:
                    await asyncio.sleep(0.8)
            schedule_cloud_backup()
            return {"ok": True, "synced": synced}
    raise HTTPException(400, "Unknown action")


ADMIN_PANEL_HTML = r"""<!DOCTYPE html>
<html lang="bn">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Stream Hub Admin</title>
<style>
  :root{--bg:#080b12;--card:#111827;--bd:#1f2937;--tx:#f8fafc;--ac:#f43f5e;}
  *{box-sizing:border-box;font-family:system-ui,-apple-system,sans-serif;}
  body{margin:0;background:var(--bg);color:var(--tx);padding:14px;max-width:860px;margin-inline:auto;}
  .card{background:var(--card);border:1px solid var(--bd);border-radius:16px;padding:15px;margin-bottom:14px;}
  h2,h3{margin:0 0 8px;}
  label{display:block;font-size:12.5px;font-weight:800;margin:12px 0 3px;color:#f1f5f9;}
  .hint{font-size:11px;color:#94a3b8;margin-bottom:5px;line-height:1.4;}
  input,textarea,select{width:100%;padding:10px 11px;border-radius:10px;border:1px solid var(--bd);background:#0b1120;color:var(--tx);font-size:13px;}
  textarea{min-height:70px;font-family:monospace;font-size:12px;}
  .row{display:flex;gap:8px;flex-wrap:wrap;}
  .btn{padding:9px 14px;border:none;border-radius:10px;background:var(--ac);color:#fff;font-weight:800;font-size:12px;cursor:pointer;}
  .btn2{background:#1e293b;border:1px solid #334155;}
  .btn-ok{background:#10b981;}
  .tabs{display:flex;gap:8px;margin-bottom:12px;}
  .tab{flex:1;padding:11px;border-radius:10px;border:1px solid var(--bd);background:var(--card);color:var(--tx);font-weight:800;cursor:pointer;}
  .tab.active{background:var(--ac);border-color:transparent;}
  .vrow{display:flex;gap:10px;align-items:center;padding:10px;border:1px solid var(--bd);border-radius:12px;margin-bottom:8px;background:#0b1120;}
  .vrow img{width:88px;height:50px;object-fit:cover;border-radius:8px;background:#000;flex-shrink:0;}
  .chk{display:flex;align-items:flex-start;gap:9px;margin-top:12px;font-size:13px;font-weight:700;cursor:pointer;}
  .chk input{width:18px;height:18px;margin-top:1px;flex-shrink:0;}
  #toast{position:fixed;bottom:18px;left:50%;transform:translateX(-50%);background:#10b981;color:#fff;padding:10px 18px;border-radius:99px;font-weight:800;font-size:12.5px;display:none;z-index:99;}
</style>
</head>
<body>
<div id="login-box" class="card" style="max-width:380px;margin:60px auto;">
  <h2>🛡️ Stream Hub Admin</h2>
  <div class="hint">আপনার Koyeb-এর WORKER_SECRET বা ADMIN_PASSWORD দিয়ে লগইন করুন</div>
  <label>পাসওয়ার্ড</label>
  <input id="pwd" type="password" placeholder="পাসওয়ার্ড লিখুন...">
  <button class="btn" style="width:100%;margin-top:12px;padding:11px;" onclick="doLogin()">🔓 লগইন করুন</button>
</div>

<div id="app" style="display:none;">
  <div class="card">
    <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;">
      <h2 style="margin:0;">🎬 Stream Hub কন্ট্রোল প্যানেল</h2>
      <button class="btn btn2" onclick="logout()">লগআউট</button>
    </div>
    <div id="health-bar" style="font-size:12px;opacity:.9;margin-top:8px;line-height:1.5;"></div>
    <div class="row" style="margin-top:10px;">
      <button class="btn btn2" onclick="syncCh()">📥 পুরোনো ভিডিও আনুন (Sync)</button>
      <button class="btn btn2" onclick="act('soft-reset')">🔄 বট রিফ্রেশ</button>
      <button class="btn btn2" onclick="act('backup')">☁️ ব্যাকআপ সেভ</button>
      <button class="btn btn2" onclick="act('hard-restart')">⚡ সার্ভার রিস্টার্ট</button>
    </div>
  </div>

  <div class="tabs">
    <button class="tab active" onclick="showTab('vids',this)">🎬 সব ভিডিও</button>
    <button class="tab" onclick="showTab('set',this)">⚙️ সেটিংস ও অ্যাডস</button>
  </div>

  <div id="tab-vids" class="card">
    <div class="row" style="justify-content:space-between;align-items:center;margin-bottom:10px;">
      <input id="vsearch" placeholder="🔍 ভিডিওর নাম লিখে খুঁজুন..." style="flex:1;" oninput="renderVids()">
      <button class="btn" onclick="delAll()">🗑️ সব ডিলিট</button>
    </div>
    <div id="vlist"></div>
  </div>

  <div id="tab-set" class="card" style="display:none;">
    <h3>🌐 ১. ওয়েবসাইট ও টেলিগ্রাম চ্যানেল</h3>
    <label>ওয়েবসাইটের নাম (Site Title)</label>
    <input id="s_site_title" placeholder="যেমন: VIP Stream Hub">

    <label>Blogger ওয়েবসাইট লিংক (URL)</label>
    <div class="hint">চ্যানেলের বাটনে ক্লিক করলে ইউজার এই লিংকে যাবে</div>
    <input id="s_blogger_url" placeholder="https://yourblog.blogspot.com">

    <label>📢 নোটিফিকেশন চ্যানেল ID (প্রতি লাইনে ১টি)</label>
    <div class="hint">যে চ্যানেলে নতুন ভিডিওর পোস্ট যাবে (বটকে অবশ্যই চ্যানেলের অ্যাডমিন করবেন)</div>
    <textarea id="s_notify_channels" placeholder="-1001234567890"></textarea>

    <label class="chk"><input type="checkbox" id="s_notify_blur_thumb"> চ্যানেলের ছবি ঝাপসা (Blur) দেখাবে (বন্ধ রাখলে ক্লিয়ার ছবি যাবে)</label>
    <label class="chk"><input type="checkbox" id="s_auto_publish"> সরাসরি অটো পাবলিশ (বন্ধ রাখলে বটে আগে টাইটেল ও থাম্বনেইল দেওয়ার বাটন আসবে)</label>

    <h3 style="margin-top:20px;">🔒 ২. ভিডিও প্লে ও Direct Link নিয়ম</h3>
    <label>ভিডিও প্লে করার মোড (Unlock Mode)</label>
    <div class="hint">কোন নিয়মে ইউজার ভিডিও দেখতে পারবে তা এখান থেকে বেছে নিন</div>
    <select id="s_unlock_mode">
      <option value="every_click">🔁 প্রতি ক্লিকেই Direct Link (যেকোনো ভিডিও ক্লিক করলেই অ্যাড খুলবে)</option>
      <option value="ad_unlock">🎬 প্রতি আলাদা ভিডিওতে ১ বার Direct Link (১টি দেখলে শুধু সেটাই খুলবে)</option>
      <option value="direct_play">▶️ সব ফ্রি প্লে (Direct Link ছাড়াই সরাসরি চলবে)</option>
    </select>

    <div class="row">
      <div style="flex:1;">
        <label>কত সেকেন্ড টাইমার (Ad Timer)?</label>
        <div class="hint">Direct Link খোলার কত সেকেন্ড পর ভিডিও প্লে হবে</div>
        <input type="number" id="s_ad_timer">
      </div>
      <div style="flex:1;">
        <label>আনলক মেয়াদ (ঘণ্টা)</label>
        <div class="hint">শুধু ২য় মোডের জন্য (কত ঘণ্টা পর আবার অ্যাড চাইবে)</div>
        <input type="number" id="s_unlock_hours">
      </div>
    </div>

    <label>🔗 Direct Link URL সমূহ (প্রতি লাইনে ১টি)</label>
    <div class="hint">একাধিক লিংক বসালে প্রতি ক্লিকে আলাদা আলাদা লিংক ওপেন হবে (বর্তমানে অ্যাক্টিভ: <b id="dl-cnt">0</b> টি)</div>
    <textarea id="s_direct_links" placeholder="https://link1.com/...&#10;https://link2.com/..."></textarea>

    <h3 style="margin-top:20px;">🔞 ৩. ১৮+ বয়স সতর্কতা (Age Gate)</h3>
    <label class="chk"><input type="checkbox" id="s_enable_age_gate"> ওয়েবসাইটে ঢোকার আগে ১৮+ বয়স ওয়ার্নিং দেখাবে</label>
    <label>কাস্টম ১৮+ মেসেজ (খালি রাখলে ডিফল্ট বাংলা মেসেজ দেখাবে)</label>
    <textarea id="s_age_gate_text"></textarea>

    <h3 style="margin-top:20px;">💰 ৪. পেজ অ্যাড কোড (Blogger Layout-এ বসালে এখানে খালি রাখুন)</h3>
    <label>Banner Ad কোড (উপরের ব্যানার)</label><textarea id="s_banner_ad_code"></textarea>
    <label>Native Ad কোড (নেটিভ ব্যানার)</label><textarea id="s_native_ad_code"></textarea>
    <label>Popunder / Social Bar কোড</label><textarea id="s_popunder_ad_code"></textarea>
    <input type="hidden" id="s_ad_every_n" value="4">

    <h3 style="margin-top:20px;">🔥 ৫. স্পিড ও ব্যান্ডউইথ সেভার (Hot-Cache)</h3>
    <label class="chk"><input type="checkbox" id="s_enable_hot_cache"> Auto Hot-Cache চালু রাখুন (জনপ্রিয় ভিডিও অটো ফাস্ট হোস্টে যাবে)</label>
    <div class="row">
      <div style="flex:1;"><label>কত ভিউয়ে হট-ক্যাশ হবে?</label><input type="number" id="s_hot_views_threshold"></div>
      <div style="flex:1;"><label>কত ঘণ্টা থাকবে?</label><input type="number" id="s_hot_ttl_hours"></div>
      <div style="flex:1;"><label>সর্বোচ্চ সাইজ (MB)</label><input type="number" id="s_hot_max_mb"></div>
    </div>
    <button class="btn btn-ok" style="width:100%;margin-top:16px;padding:13px;font-size:14px;" onclick="saveSettings()">💾 সব সেটিংস সেভ করুন</button>
  </div>
</div>

<input type="file" id="thpick" accept="image/*" style="display:none">
<div id="toast"></div>

<script>
let tok = localStorage.getItem('vsh_adm_tok') || '';
let state = { settings: {}, videos: [] };
let editThumbId = 0;

function toast(m, err){
  const t = document.getElementById('toast');
  t.textContent = m; t.style.background = err ? '#e11d48' : '#10b981';
  t.style.display = 'block'; setTimeout(() => t.style.display = 'none', 2800);
}
async function api(url, method='GET', body=null){
  const opt = { method, headers: { 'X-Admin-Token': tok } };
  if (body) { opt.headers['Content-Type'] = 'application/json'; opt.body = JSON.stringify(body); }
  const r = await fetch(url, opt);
  if (r.status === 401) { logout(); throw new Error('আবার লগইন করুন'); }
  const d = await r.json();
  if (!r.ok) throw new Error(d.detail || 'Error');
  return d;
}
async function doLogin(){
  const pwd = document.getElementById('pwd').value;
  try {
    const r = await fetch('/api/admin/login', { method:'POST', headers:{'Content-Type':'application/json'}, body:JSON.stringify({password:pwd}) });
    const d = await r.json();
    if (!r.ok) throw new Error(d.detail || 'পাসওয়ার্ড ভুল হয়েছে');
    tok = d.token; localStorage.setItem('vsh_adm_tok', tok);
    loadState();
  } catch(e){ toast(e.message, true); }
}
function logout(){ tok=''; localStorage.removeItem('vsh_adm_tok'); document.getElementById('app').style.display='none'; document.getElementById('login-box').style.display='block'; }
function showTab(id, btn){
  document.getElementById('tab-vids').style.display = id==='vids'?'block':'none';
  document.getElementById('tab-set').style.display = id==='set'?'block':'none';
  document.querySelectorAll('.tab').forEach(b => b.classList.remove('active'));
  btn.classList.add('active');
}
async function loadState(){
  try {
    state = await api('/api/admin/state');
    document.getElementById('login-box').style.display='none';
    document.getElementById('app').style.display='block';
    const h = state.health;
    document.getElementById('health-bar').innerHTML = `🤖 বট চালু: <b>${h.bots_connected}/${h.bots_total}</b> • 💾 RAM: <b>${h.ram_mb} MB</b> • 🎞️ FFmpeg: <b>${h.ffmpeg?'✅':'❌'}</b> • 🎬 মোট ভিডিও: <b>${state.videos.length}</b>`;
    document.getElementById('dl-cnt').textContent = state.direct_links_count || 0;
    fillSettings(state.settings);
    renderVids();
  } catch(e){ toast(e.message, true); }
}
function fillSettings(s){
  ['site_title','blogger_url','notify_channels','age_gate_text','unlock_mode','ad_timer','unlock_hours','banner_ad_code','native_ad_code','popunder_ad_code','direct_links','ad_every_n','hot_views_threshold','hot_ttl_hours','hot_max_mb'].forEach(k => {
    const el = document.getElementById('s_'+k); if (el) el.value = s[k] ?? '';
  });
  ['notify_blur_thumb','auto_publish','enable_age_gate','enable_hot_cache'].forEach(k => {
    const el = document.getElementById('s_'+k); if (el) el.checked = Boolean(s[k]);
  });
}
async function saveSettings(){
  const p = {};
  ['site_title','blogger_url','notify_channels','age_gate_text','unlock_mode','banner_ad_code','native_ad_code','popunder_ad_code','direct_links'].forEach(k => p[k] = document.getElementById('s_'+k).value);
  ['ad_timer','unlock_hours','ad_every_n','hot_views_threshold','hot_ttl_hours','hot_max_mb'].forEach(k => p[k] = Number(document.getElementById('s_'+k).value || 0));
  ['notify_blur_thumb','auto_publish','enable_age_gate','enable_hot_cache'].forEach(k => p[k] = document.getElementById('s_'+k).checked);
  try { await api('/api/admin/settings','POST',p); toast('✅ সব সেটিংস সেভ হয়েছে!'); loadState(); } catch(e){ toast(e.message,true); }
}
function renderVids(){
  const q = (document.getElementById('vsearch').value || '').toLowerCase();
  const box = document.getElementById('vlist'); box.innerHTML = '';
  state.videos.filter(v => !q || v.title.toLowerCase().includes(q)).forEach(v => {
    const d = document.createElement('div'); d.className = 'vrow';
    const th = v.thumb_msg_id ? `/p/thumb/${v.thumb_msg_id}?blur=0` : '';
    d.innerHTML = `
      ${th ? `<img src="${th}">` : '<div style="width:88px;height:50px;background:#000;border-radius:8px;"></div>'}
      <div style="flex:1;min-width:0;">
        <div style="font-weight:800;font-size:13px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;">${v.status==='draft'?'📝 [ড্রাফট] ':''}${v.title}</div>
        <div style="font-size:11px;opacity:.75;">ID #${v.msg_id} • 👁 ${v.views} • 👍 ${v.likes} • ${(v.tags||[]).join(', ')}</div>
        <div class="row" style="margin-top:6px;">
          ${v.status==='draft'?`<button class="btn btn-ok" onclick="pubVid(${v.msg_id})">✅ পাবলিশ</button>`:''}
          <button class="btn btn2" onclick="editVid(${v.msg_id})">✏️ এডিট</button>
          <button class="btn btn2" onclick="pickThumb(${v.msg_id})">🖼️ ছবি</button>
          <button class="btn" onclick="delVid(${v.msg_id})">🗑️</button>
        </div>
      </div>`;
    box.appendChild(d);
  });
}
async function pubVid(id){ await api(`/api/admin/video/${id}/edit`,'POST',{status:'published'}); toast('✅ পাবলিশ হয়েছে!'); loadState(); }
async function editVid(id){
  const v = state.videos.find(x => x.msg_id === id);
  const t = prompt('নতুন টাইটেল:', v.title); if (t===null) return;
  const tg = prompt('ট্যাগ (কমা দিয়ে):', (v.tags||[]).join(', ')); if (tg===null) return;
  await api(`/api/admin/video/${id}/edit`,'POST',{title:t,tags:tg}); toast('✅ আপডেট হয়েছে!'); loadState();
}
function pickThumb(id){ editThumbId=id; const p=document.getElementById('thpick'); p.value=''; p.click(); }
document.getElementById('thpick').onchange = e => {
  const f = e.target.files[0]; if (!f || !editThumbId) return;
  const rd = new FileReader();
  rd.onload = ev => {
    const im = new Image();
    im.onload = async () => {
      const cv = document.createElement('canvas'), r = Math.min(1,1280/im.width,720/im.height);
      cv.width = Math.round(im.width*r); cv.height = Math.round(im.height*r);
      cv.getContext('2d').drawImage(im,0,0,cv.width,cv.height);
      await api(`/api/admin/video/${editThumbId}/thumb`,'POST',{photo_base64:cv.toDataURL('image/jpeg',0.85)});
      toast('✅ থাম্বনেইল আপডেট হয়েছে!'); loadState();
    };
    im.src = ev.target.result;
  };
  rd.readAsDataURL(f);
};
async function delVid(id){ if(!confirm('ভিডিওটি ডিলিট করবেন?'))return; await api(`/api/admin/video/${id}/delete`,'POST',{}); toast('🗑️ ডিলিট হয়েছে'); loadState(); }
async function delAll(){ if(!confirm('সতর্কতা: সব ভিডিও ডিলিট করবেন?'))return; await api('/api/admin/delete-all','POST',{}); toast('🗑️ সব ডিলিট হয়েছে'); loadState(); }
async function act(a){ await api('/api/admin/action','POST',{action:a}); toast('✅ সম্পন্ন হয়েছে'); }
async function syncCh(){
  const s=prompt('শুরুর Message ID:','1'); if(!s)return;
  const e=prompt('শেষের Message ID:',String(Number(s)+150)); if(!e)return;
  const r = await api('/api/admin/action','POST',{action:'backfill',start_id:Number(s),end_id:Number(e)});
  toast('✅ সিঙ্ক সম্পন্ন: '+(r.synced||0)+' টি'); loadState();
}
if (tok) loadState();
</script>
</body>
</html>"""


@app.get("/admin", response_class=HTMLResponse)
async def admin_panel():
    return HTMLResponse(ADMIN_PANEL_HTML)
