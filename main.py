import asyncio
import base64
import hashlib
import hmac
import html
import io
import logging
import os
import resource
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
from pyrogram.types import Message

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
log = logging.getLogger("koyeb_stream_bot")

# ================= ENV CONFIG =================
API_ID = int(os.getenv("API_ID", "0"))
API_HASH = os.getenv("API_HASH", "")
BOT_TOKENS = [t.strip() for t in os.getenv("BOT_TOKENS", "").split(",") if t.strip()]
STORAGE_CHANNEL_ID = int(os.getenv("STORAGE_CHANNEL_ID", "0"))
ADMIN_IDS = {int(x.strip()) for x in os.getenv("ADMIN_IDS", "").split(",") if x.strip().lstrip("-").isdigit()}

MAIN_BASE_URL = os.getenv("MAIN_BASE_URL", "").rstrip("/")
SELF_PUBLIC_URL = os.getenv("SELF_PUBLIC_URL", "").rstrip("/")

WORKER_SECRET = os.getenv("WORKER_SECRET", "change_this_super_secret")
WORKER_ID = os.getenv("WORKER_ID", "koyeb-1")

CHUNK_SIZE = 1024 * 1024  # Exact 1 MiB chunk for Pyrogram stream_media
MAX_THUMB_CACHE = 180
MAX_MSG_CACHE = 250
MAX_CHUNK_CACHE = 45      # ~45 MB RAM cap (safe for 512MB Koyeb Free Tier)
MSG_TTL_SEC = 1800

# ================= GLOBAL STATE =================
clients: List[Client] = []
client_loads: dict[int, int] = {}
client_cooldowns: dict[int, float] = {}
thumb_cache: OrderedDict[str, bytes] = OrderedDict()
msg_cache: OrderedDict[int, tuple[float, Message]] = OrderedDict()
chunk_cache: OrderedDict[tuple[int, int], bytes] = OrderedDict()
inflight_chunks: set[tuple[int, int]] = set()
start_time = time.time()
sync_lock = asyncio.Lock()


def verify_token(token: str, exp: int, scope: str) -> bool:
    if exp < int(time.time()):
        return False
    expected = hmac.new(
        WORKER_SECRET.encode(), f"{scope}:{exp}".encode(), hashlib.sha256
    ).hexdigest()
    return hmac.compare_digest(token, expected)


def get_ram_mb() -> float:
    rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return round(rss_kb / 1024, 1)


def pick_client() -> tuple[int, Client]:
    if not clients:
        raise HTTPException(status_code=503, detail="No active stream bots")
    now = time.time()
    available = [
        (i, c) for i, c in enumerate(clients)
        if getattr(c, "is_connected", False) and client_cooldowns.get(i, 0) <= now
    ]
    if not available:
        available = [(i, c) for i, c in enumerate(clients) if getattr(c, "is_connected", False)]
    if not available:
        raise HTTPException(status_code=503, detail="Stream bots reconnecting")
    idx, cli = min(available, key=lambda x: client_loads.get(x[0], 0))
    return idx, cli


async def get_cached_message(msg_id: int) -> tuple[int, Client, Message]:
    now = time.time()
    cached = msg_cache.get(msg_id)
    if cached and (now - cached[0]) < MSG_TTL_SEC:
        msg_cache.move_to_end(msg_id)
        idx, cli = pick_client()
        return idx, cli, cached[1]

    idx, cli = pick_client()
    try:
        msg = await cli.get_messages(STORAGE_CHANNEL_ID, msg_id)
    except FloodWait as fw:
        client_cooldowns[idx] = time.time() + fw.value + 2
        idx, cli = pick_client()
        msg = await cli.get_messages(STORAGE_CHANNEL_ID, msg_id)

    if msg and not msg.empty:
        msg_cache[msg_id] = (now, msg)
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
    if chunk_idx < 0 or key in chunk_cache or key in inflight_chunks:
        return
    inflight_chunks.add(key)
    idx = -1
    try:
        idx, cli, msg = await get_cached_message(msg_id)
        media = (msg.video or msg.document) if msg else None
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
        pass
    finally:
        if idx >= 0:
            client_loads[idx] = max(0, client_loads.get(idx, 1) - 1)
        inflight_chunks.discard(key)


def parse_video_meta(msg: Message) -> Optional[dict]:
    media = msg.video or msg.document
    if not media:
        return None
    if msg.document and not (msg.document.mime_type or "").startswith("video/"):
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


async def push_to_main(items: list[dict]):
    if not MAIN_BASE_URL or not items:
        return
    url = f"{MAIN_BASE_URL}/api/p/vip_stream_hub/ingest"
    try:
        async with httpx.AsyncClient(timeout=15) as hc:
            r = await hc.post(
                url,
                json={"worker_id": WORKER_ID, "items": items},
                headers={"X-Worker-Secret": WORKER_SECRET},
            )
            log.info(f"Synced {len(items)} item(s) -> HTTP {r.status_code}")
    except Exception as e:
        log.error(f"Webhook sync error: {e}")


async def start_clients():
    global clients
    await stop_clients()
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
                meta = parse_video_meta(message)
                if meta:
                    await push_to_main([meta])

            @cli.on_message(filters.private & (filters.video | filters.document))
            async def on_private_admin_video(client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    return
                try:
                    copied = await message.copy(STORAGE_CHANNEL_ID)
                    full_msg = await client.get_messages(STORAGE_CHANNEL_ID, copied.id)
                    meta = parse_video_meta(full_msg)
                    if meta:
                        await push_to_main([meta])
                        await message.reply_text(
                            f"✅ <b>Online Stream-এ যুক্ত হয়েছে!</b>\n"
                            f"🎬 <b>Title:</b> {html.escape(meta['title'])}\n"
                            f"🆔 <b>Msg ID:</b> <code>{meta['msg_id']}</code>",
                            parse_mode=enums.ParseMode.HTML,
                        )
                except Exception as ex:
                    await message.reply_text(f"❌ আপলোড ব্যর্থ: {ex}")

            @cli.on_message(filters.command(["start", "status"]) & filters.private)
            async def cmd_status(_client: Client, message: Message):
                uid = message.from_user.id if message.from_user else 0
                if ADMIN_IDS and uid not in ADMIN_IDS:
                    await message.reply_text("🎬 এই বটটি শুধুমাত্র ভিডিও স্ট্রিমিংয়ের জন্য ব্যবহৃত হয়।")
                    return
                await message.reply_text(
                    f"✅ <b>Stream Worker <code>{html.escape(WORKER_ID)}</code> Active</b>\n"
                    f"🤖 Bot Pool: <b>{len(clients)}</b> টি\n"
                    f"💾 RAM: <b>{get_ram_mb()} MB</b> | Chunks Cached: <b>{len(chunk_cache)}</b>\n"
                    f"⏱️ Uptime: <b>{int(time.time() - start_time)}s</b>\n\n"
                    f"📤 নতুন ভিডিও যোগ করতে সরাসরি আমাকে বা Storage Channel-এ ভিডিও ফরওয়ার্ড করুন।",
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
    if not API_ID or not API_HASH or not BOT_TOKENS or not STORAGE_CHANNEL_ID:
        log.error("Missing required ENV: API_ID, API_HASH, BOT_TOKENS, STORAGE_CHANNEL_ID")
    else:
        await start_clients()
    t_watch = asyncio.create_task(watchdog_loop())
    t_alive = asyncio.create_task(mutual_keep_alive_loop())
    yield
    t_watch.cancel()
    t_alive.cancel()
    await stop_clients()


app = FastAPI(title="Koyeb Turbo Stream Worker", lifespan=lifespan)
app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["GET", "HEAD", "POST", "OPTIONS"],
    allow_headers=["*"],
    expose_headers=["Content-Range", "Accept-Ranges", "Content-Length"],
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
        "ram_mb": get_ram_mb(),
        "uptime_sec": int(time.time() - start_time),
    }


@app.post("/sys/prewarm/{msg_id}")
async def prewarm_video(msg_id: int, secret: str = Query(...)):
    """Preloads message metadata, first 2 chunks & tail chunk (MP4 moov atom) into RAM."""
    if not hmac.compare_digest(secret, WORKER_SECRET):
        raise HTTPException(status_code=403, detail="Forbidden")
    _, _, msg = await get_cached_message(msg_id)
    media = (msg.video or msg.document) if msg else None
    if not media:
        return {"ok": False}
    last_chunk = max(0, (int(media.file_size) - 1) // CHUNK_SIZE)
    asyncio.create_task(prefetch_chunk(msg_id, 0))
    if last_chunk > 0:
        asyncio.create_task(prefetch_chunk(msg_id, last_chunk))
    if last_chunk > 1:
        asyncio.create_task(prefetch_chunk(msg_id, 1))
    return {"ok": True}


@app.post("/sys/soft-reset")
async def soft_reset(secret: str = Query(...)):
    if not hmac.compare_digest(secret, WORKER_SECRET):
        raise HTTPException(status_code=403, detail="Forbidden")
    msg_cache.clear()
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
    if end_id < start_id or (end_id - start_id) > 300:
        raise HTTPException(status_code=400, detail="Max 300 messages per sync call")
    async with sync_lock:
        _, cli = pick_client()
        ids = list(range(start_id, end_id + 1))
        msgs = await cli.get_messages(STORAGE_CHANNEL_ID, ids)
        items = []
        for m in msgs:
            if m and not m.empty:
                meta = parse_video_meta(m)
                if meta:
                    items.append(meta)
        await push_to_main(items)
        return {"ok": True, "synced": len(items)}


@app.get("/thumb/{thumb_msg_id}")
async def get_thumb(
    thumb_msg_id: int,
    token: str = Query(...),
    exp: int = Query(...),
    blur: int = Query(1),
):
    if not verify_token(token, exp, f"thumb:{thumb_msg_id}:{blur}"):
        raise HTTPException(status_code=403, detail="Invalid/Expired token")

    cache_key = f"{thumb_msg_id}:{blur}"
    if cache_key in thumb_cache:
        thumb_cache.move_to_end(cache_key)
        return Response(
            content=thumb_cache[cache_key],
            media_type="image/jpeg",
            headers={"Cache-Control": "public, max-age=300"},
        )

    idx, cli, msg = await get_cached_message(thumb_msg_id)
    try:
        if not msg or msg.empty:
            raise HTTPException(status_code=404, detail="Not found")

        file_id = None
        if msg.photo:
            file_id = msg.photo.file_id
        else:
            media = msg.video or msg.document
            if media and getattr(media, "thumbs", None):
                file_id = media.thumbs[0].file_id

        if not file_id:
            raise HTTPException(status_code=404, detail="No thumbnail")

        bio = await cli.download_media(file_id, in_memory=True)
        raw_bytes = bytes(bio.getvalue())

        if blur == 1:
            img = Image.open(io.BytesIO(raw_bytes)).convert("RGB")
            img = img.filter(ImageFilter.GaussianBlur(radius=24))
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
            headers={"Cache-Control": "public, max-age=300"},
        )
    except FloodWait as fw:
        client_cooldowns[idx] = time.time() + fw.value + 2
        raise HTTPException(status_code=429, detail="Retry")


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
    media = (msg.video or msg.document) if msg else None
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
        try:
            # 1. Serve leading chunks instantly from RAM if already cached
            while cur <= end_chunk:
                cached_bytes = chunk_cache.get((msg_id, cur))
                if cached_bytes is None:
                    break
                chunk_cache.move_to_end((msg_id, cur))
                s_cut = first_part_cut if cur == start_chunk else 0
                e_cut = last_part_cut if cur == end_chunk else len(cached_bytes)
                yield cached_bytes[s_cut:e_cut]
                cur += 1

            # 2. Stream remaining uncached chunks from Telegram & store in RAM
            if cur <= end_chunk:
                rem_count = (end_chunk - cur) + 1
                async for raw_chunk in cli.stream_media(msg, offset=cur, limit=rem_count):
                    if not raw_chunk or cur > end_chunk:
                        break
                    ch_bytes = bytes(raw_chunk)
                    put_chunk_cache(msg_id, cur, ch_bytes)
                    s_cut = first_part_cut if cur == start_chunk else 0
                    e_cut = last_part_cut if cur == end_chunk else len(ch_bytes)
                    yield ch_bytes[s_cut:e_cut]
                    cur += 1

            # 3. Read-ahead prefetch next 1 chunk so playback never stalls
            if end_chunk + 1 < total_chunks:
                asyncio.create_task(prefetch_chunk(msg_id, end_chunk + 1))
        except FloodWait as fw:
            client_cooldowns[idx] = time.time() + fw.value + 2
        finally:
            client_loads[idx] = max(0, client_loads.get(idx, 1) - 1)

    return StreamingResponse(byte_generator(), status_code=status_code, media_type=mime_type, headers=headers)
