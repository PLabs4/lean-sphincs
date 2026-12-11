#!/usr/bin/env python3
"""Serve the public test page and keep shared generation history."""

import html
import io
import json
import os
import queue
import secrets
import threading
import uuid
from datetime import datetime, timezone
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, quote, urlparse

ROOT = os.path.dirname(os.path.abspath(__file__))
DATA_DIR = os.path.join(ROOT, "data")
DATA_FILE = os.path.join(DATA_DIR, "history.json")
SHARE_FILE = os.path.join(DATA_DIR, "shares.json")
MAX_SHARES = 2000
HOST = os.environ.get("PUBLIC_TEST_HOST") or os.environ.get("PQA_HOST", "127.0.0.1")
PORT = int(os.environ.get("PUBLIC_TEST_PORT") or os.environ.get("PQA_PORT", "8767"))
MAX_RECORDS = 2000
MAX_BODY = 8192
PAGE_SIZE = 20

FIELDS = (
    "end",
    "environment",
    "browser",
    "modelOrChip",
    "processor",
    "cores",
    "logicalCores",
    "memory",
    "memoryTier",
    "architecture",
    "os",
    "profile",
    "elapsed",
    "result",
)

lock = threading.Lock()
clients = []


def load_history():
    if not os.path.exists(DATA_FILE):
        return []
    try:
        with open(DATA_FILE, "r", encoding="utf-8") as handle:
            data = json.load(handle)
        return data if isinstance(data, list) else []
    except (OSError, json.JSONDecodeError):
        return []


def save_history(records):
    os.makedirs(DATA_DIR, exist_ok=True)
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as handle:
        json.dump(records, handle, ensure_ascii=False, indent=2)
    os.replace(tmp, DATA_FILE)


history = load_history()


def load_shares():
    if not os.path.exists(SHARE_FILE):
        return {}
    try:
        with open(SHARE_FILE, "r", encoding="utf-8") as handle:
            data = json.load(handle)
        return data if isinstance(data, dict) else {}
    except (OSError, json.JSONDecodeError):
        return {}


def save_shares(records):
    os.makedirs(DATA_DIR, exist_ok=True)
    tmp = SHARE_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as handle:
        json.dump(records, handle, ensure_ascii=False, indent=2)
    os.replace(tmp, SHARE_FILE)


shares = load_shares()


def clean_record(payload):
    if not isinstance(payload, dict):
        return None
    record = {}
    for field in FIELDS:
        value = payload.get(field, "")
        if value is None:
            value = ""
        text = str(value).strip()
        if len(text) > 200:
            return None
        record[field] = text
    if record["end"] not in ("Desktop", "Mobile"):
        return None
    if record["profile"] not in (
        "EOA",
        "PQA-Standard",
        "PQA-Automated",
        "PQA-Standard base",
        "PQA-Automated base",
        "PQA-Standard Blake2",
        "PQA-Automated Blake2",
    ):
        return None
    if record["result"] not in ("Success", "Failed"):
        return None
    if not record["elapsed"]:
        return None
    participant = str(payload.get("participantId", "")).strip()
    if participant and (len(participant) > 64 or not all(ch.isalnum() or ch == "-" for ch in participant)):
        return None
    wallet = str(payload.get("walletAddress", "") or "").strip()
    if wallet:
        if len(wallet) != 42 or not wallet.startswith("0x") or any(ch not in "0123456789abcdefABCDEF" for ch in wallet[2:]):
            return None
        wallet = wallet.lower()
    wallet_name = str(payload.get("walletName", "") or "").strip()
    if len(wallet_name) > 80:
        return None
    record["participantId"] = participant
    record["walletAddress"] = wallet
    record["walletName"] = wallet_name if wallet else ""
    record["id"] = uuid.uuid4().hex
    record["time"] = datetime.now(timezone.utc).isoformat()
    return record


def public_record(record):
    return {key: value for key, value in record.items() if key not in ("participantId", "walletAddress", "walletName")}


def participant_count(records):
    ids = set()
    legacy = False
    for record in records:
        participant = record.get("participantId")
        if participant:
            ids.add(participant)
        else:
            legacy = True
    return len(ids) + (1 if legacy else 0)


def history_page(query):
    end = (query.get("end") or ["all"])[0]
    try:
        offset = max(0, int((query.get("offset") or ["0"])[0]))
    except ValueError:
        offset = 0
    try:
        limit = int((query.get("limit") or [str(PAGE_SIZE)])[0])
    except ValueError:
        limit = PAGE_SIZE
    if (query.get("all") or [""])[0] == "1":
        limit = MAX_RECORDS
        offset = 0
    else:
        limit = min(100, max(1, limit))
    with lock:
        records = list(history)
        participants = participant_count(history)
    if end in ("Desktop", "Mobile"):
        records = [record for record in records if record.get("end") == end]
    page = [public_record(record) for record in records[offset:offset + limit]]
    return {
        "records": page,
        "total": len(records),
        "participants": participants,
        "offset": offset,
        "limit": limit,
    }


def stats_payload():
    with lock:
        return {
            "participants": participant_count(history),
            "total": len(history),
        }


def broadcast():
    payload = ("data: " + json.dumps(stats_payload(), ensure_ascii=False) + "\n\n").encode("utf-8")
    with lock:
        listeners = list(clients)
    for listener in listeners:
        listener.put(payload)


def share_value(query, key, fallback="—", limit=90):
    value = (query.get(key) or [fallback])[0]
    value = "".join(ch for ch in str(value) if ch.isprintable()).strip()
    return value[:limit] or fallback


def share_params(query):
    return {
        "eoa": share_value(query, "eoa"),
        "std": share_value(query, "std"),
        "auto": share_value(query, "auto"),
        "stdBlake": share_value(query, "stdBlake", ""),
        "autoBlake": share_value(query, "autoBlake", ""),
        "device": share_value(query, "device", "", 140),
    }


def share_query(params):
    return "&".join(
        "%s=%s" % (key, quote(params[key], safe=""))
        for key in ("eoa", "std", "auto", "stdBlake", "autoBlake", "device")
        if params.get(key)
    )


def clean_share(payload):
    if not isinstance(payload, dict):
        return None
    params = {}
    for key, limit in (("eoa", 90), ("std", 90), ("auto", 90), ("stdBlake", 90), ("autoBlake", 90), ("device", 140)):
        value = payload.get(key, "")
        if value is None:
            value = ""
        text = "".join(ch for ch in str(value) if ch.isprintable()).strip()
        if len(text) > limit:
            return None
        params[key] = text
    if not params["eoa"] or not params["std"] or not params["auto"]:
        return None
    return params


def store_share(params):
    with lock:
        token = secrets.token_hex(5)
        while token in shares:
            token = secrets.token_hex(5)
        shares[token] = {
            "eoa": params["eoa"],
            "std": params["std"],
            "auto": params["auto"],
            "stdBlake": params.get("stdBlake") or "",
            "autoBlake": params.get("autoBlake") or "",
            "device": params["device"],
            "time": datetime.now(timezone.utc).isoformat(),
        }
        if len(shares) > MAX_SHARES:
            oldest = sorted(shares.items(), key=lambda item: item[1].get("time", ""))
            for key, _value in oldest[: len(shares) - MAX_SHARES]:
                shares.pop(key, None)
        save_shares(shares)
    return token


def share_token(value):
    token = str(value or "").strip()
    if not token or len(token) > 32 or not token.isalnum():
        return ""
    return token


def share_from_token(token):
    token = share_token(token)
    if not token:
        return None
    with lock:
        item = shares.get(token)
        if not item:
            return None
        return {
            "eoa": item.get("eoa") or "—",
            "std": item.get("std") or "—",
            "auto": item.get("auto") or "—",
            "stdBlake": item.get("stdBlake") or "",
            "autoBlake": item.get("autoBlake") or "",
            "device": item.get("device") or "",
        }


def share_token_from_path(path):
    for prefix in ("/s/", "/share/"):
        if path.startswith(prefix):
            return share_token(path[len(prefix):].strip("/"))
    return ""


def card_font(size, chinese=False, bold=False):
    from PIL import ImageFont

    if chinese:
        candidates = [
            "/System/Library/Fonts/STHeiti Medium.ttc",
            "/usr/share/fonts/opentype/noto/NotoSansCJK-Bold.ttc",
            "/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc",
            "/usr/share/fonts/truetype/noto/NotoSansCJK-Regular.ttc",
        ]
    elif bold:
        candidates = [
            "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        ]
    else:
        candidates = [
            "/System/Library/Fonts/Supplemental/Arial.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        ]
    for path in candidates:
        try:
            return ImageFont.truetype(path, size=size)
        except OSError:
            continue
    return ImageFont.load_default()


def fit_font(draw, text, max_width, size, chinese=False, bold=False):
    while size > 18:
        font = card_font(size, chinese=chinese, bold=bold)
        box = draw.textbbox((0, 0), text, font=font)
        if box[2] - box[0] <= max_width:
            return font
        size -= 2
    return card_font(size, chinese=chinese, bold=bold)


def render_share_card(params):
    try:
        from PIL import Image, ImageDraw
    except ImportError:
        fallback = os.path.join(ROOT, "share-card.png")
        with open(fallback, "rb") as handle:
            return handle.read()

    width, height = 1200, 630
    image = Image.new("RGB", (width, height), (8, 17, 31))
    pixels = image.load()
    for y in range(height):
        for x in range(width):
            t = (x / width) * 0.55 + (y / height) * 0.45
            pixels[x, y] = (int(8 + 18 * t), int(17 + 31 * t), int(31 + 72 * t))
    draw = ImageDraw.Draw(image, "RGBA")
    for x in range(0, width, 48):
        draw.line([(x, 0), (x, height)], fill=(255, 255, 255, 8), width=1)
    for y in range(0, height, 48):
        draw.line([(0, y), (width, y)], fill=(255, 255, 255, 7), width=1)
    draw.ellipse([930, -170, 1280, 180], fill=(112, 72, 232, 26))

    left, right = 64, 1136

    # Brand row: test stage on the left, leanSPHINCS as the visual sign-off on the right.
    draw.rounded_rectangle([left, 40, left + 226, 80], radius=20, fill=(66, 99, 235, 48), outline=(129, 140, 248, 90), width=1)
    draw.text((left + 20, 50), "EARLY BENCHMARK", font=card_font(17, bold=True), fill=(199, 210, 254))
    powered = "Powered by leanSPHINCS"
    powered_font = card_font(23, bold=True)
    powered_box = draw.textbbox((0, 0), powered, font=powered_font)
    draw.text((right - (powered_box[2] - powered_box[0]), 48), powered, font=powered_font, fill=(219, 234, 254))

    title = "Post-Quantum Account Generation"
    title_font = fit_font(draw, title, right - left, 48, bold=True)
    draw.text((left, 100), title, font=title_font, fill=(255, 255, 255))

    # Main results: base and Blake2 multi-core runs, with both profiles equally weighted.
    main_w, gap, main_h = 524, 24, 112
    main_metrics = [
        ("PQA-STANDARD · BASE", params["std"] or "—", "b = 10 · multi-core", (96, 165, 250), (191, 219, 254)),
        ("PQA-AUTOMATED · BASE", params["auto"] or "—", "b = 18 · multi-core", (167, 139, 250), (221, 214, 254)),
        ("PQA-STANDARD · BLAKE2", params.get("stdBlake") or "—", "b = 10 · multi-core", (251, 146, 60), (254, 215, 170)),
        ("PQA-AUTOMATED · BLAKE2", params.get("autoBlake") or "—", "b = 18 · multi-core", (251, 191, 36), (253, 230, 138)),
    ]
    for index, (label, value, profile, color, label_color) in enumerate(main_metrics):
        col = index % 2
        row = index // 2
        x = left + col * (main_w + gap)
        y = 168 + row * (main_h + 12)
        draw.rounded_rectangle(
            [x, y, x + main_w, y + main_h],
            radius=20,
            fill=(255, 255, 255, 17),
            outline=(255, 255, 255, 48),
            width=1,
        )
        draw.rectangle([x, y, x + main_w, y + 5], fill=color)
        draw.text((x + 24, y + 18), label, font=card_font(18, bold=True), fill=label_color)
        profile_font = card_font(16, bold=True)
        profile_box = draw.textbbox((0, 0), profile, font=profile_font)
        draw.text((x + main_w - 24 - (profile_box[2] - profile_box[0]), y + 20), profile, font=profile_font, fill=(226, 232, 240))
        value_font = fit_font(draw, value, main_w - 48, 40, bold=True)
        draw.text((x + 24, y + 52), value, font=value_font, fill=(255, 255, 255))

    # Baseline: EOA stays visible, but as one slim comparison strip.
    base_y, base_h = 420, 78
    draw.rounded_rectangle(
        [left, base_y, right, base_y + base_h],
        radius=18,
        fill=(255, 255, 255, 11),
        outline=(255, 255, 255, 32),
        width=1,
    )
    draw.rectangle([left, base_y, right, base_y + 4], fill=(148, 163, 184))
    draw.text((left + 28, base_y + 16), "EOA", font=card_font(19, bold=True), fill=(203, 213, 225))
    draw.text((left + 28, base_y + 48), "Traditional account", font=card_font(16), fill=(148, 163, 184))
    eoa_font = fit_font(draw, params["eoa"], 420, 40, bold=True)
    eoa_box = draw.textbbox((0, 0), params["eoa"], font=eoa_font)
    draw.text((right - 28 - (eoa_box[2] - eoa_box[0]), base_y + 22), params["eoa"], font=eoa_font, fill=(255, 255, 255))

    # Device as a pill, so the test conditions survive Twitter's small rendering.
    if params["device"]:
        device_font = fit_font(draw, params["device"], 760, 24)
        device_box = draw.textbbox((0, 0), params["device"], font=device_font)
        device_w = (device_box[2] - device_box[0]) + 76
        pill_y = 528
        draw.rounded_rectangle(
            [left, pill_y, left + device_w, pill_y + 48],
            radius=24,
            fill=(12, 166, 120, 26),
            outline=(94, 234, 212, 85),
            width=1,
        )
        draw.ellipse([left + 20, pill_y + 19, left + 30, pill_y + 29], fill=(45, 212, 191))
        draw.text((left + 44, pill_y + 11), params["device"], font=device_font, fill=(226, 232, 240))

    output = io.BytesIO()
    image.save(output, "PNG", optimize=True)
    return output.getvalue()


class Handler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=ROOT, **kwargs)

    def log_message(self, format, *args):
        print("[%s] %s" % (self.log_date_time_string(), format % args))

    def send_json(self, status, payload):
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def send_bytes(self, status, body, content_type, cache="public, max-age=300"):
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", cache)
        self.end_headers()
        self.wfile.write(body)

    def public_base(self):
        proto = self.headers.get("X-Forwarded-Proto") or "http"
        host = self.headers.get("X-Forwarded-Host") or self.headers.get("Host") or ("127.0.0.1:%s" % PORT)
        prefix = (
            os.environ.get("PUBLIC_TEST_PREFIX")
            or os.environ.get("PQA_PUBLIC_PREFIX")
            or self.headers.get("X-Public-Prefix")
            or ""
        )
        return "%s://%s%s" % (proto, host, prefix.rstrip("/"))

    def send_share_page(self, query, token=""):
        stored = share_from_token(token) if token else None
        params = stored or share_params(query)
        query_text = share_query(params)
        base = self.public_base()
        if stored:
            image_url = base + "/share-card.png?id=" + quote(token, safe="") + "&img=4"
            page_url = base + "/s/" + token
        else:
            image_url = base + "/share-card.png" + ("?" + query_text + "&img=4" if query_text else "?img=4")
            page_url = base + "/share" + ("?" + query_text if query_text else "")
        home_url = base + "/"
        description = "EOA %s · PQA-Standard base %s · PQA-Automated base %s · PQA-Standard Blake2 %s · PQA-Automated Blake2 %s" % (
            params["eoa"],
            params["std"],
            params["auto"],
            params.get("stdBlake") or "—",
            params.get("autoBlake") or "—",
        )
        if params["device"]:
            description += " · " + params["device"]
        title = "Post-Quantum Account Generation: Early Benchmark"
        body = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
<meta name="description" content="{html.escape(description)}">
<meta property="og:type" content="website">
<meta property="og:title" content="{html.escape(title)}">
<meta property="og:description" content="{html.escape(description)}">
<meta property="og:url" content="{html.escape(page_url)}">
<meta property="og:image" content="{html.escape(image_url)}">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:title" content="{html.escape(title)}">
<meta name="twitter:description" content="{html.escape(description)}">
<meta name="twitter:image" content="{html.escape(image_url)}">
<style>body{{margin:0;background:#0b1526;color:#fff;font-family:system-ui,-apple-system,sans-serif}}main{{width:min(920px,calc(100% - 32px));margin:32px auto}}img{{width:100%;height:auto;border-radius:18px}}a{{color:#a5b4fc}}</style>
</head><body><main><img src="{html.escape(image_url)}" alt="{html.escape(title)}"><p><a href="{html.escape(home_url)}">Open the benchmark</a></p></main></body></html>"""
        self.send_bytes(200, body.encode("utf-8"), "text/html; charset=utf-8", cache="no-store")

    def do_GET(self):
        parsed = urlparse(self.path)
        path = parsed.path
        query = parse_qs(parsed.query)
        if path == "/share":
            self.send_share_page(query)
            return
        token = share_token_from_path(path)
        if token and (path.startswith("/s/") or path.startswith("/share/")):
            self.send_share_page(query, token)
            return
        if path == "/share-card.png":
            stored = share_from_token((query.get("id") or [""])[0])
            self.send_bytes(200, render_share_card(stored or share_params(query)), "image/png", cache="no-store")
            return
        if path.startswith("/data/") or path == "/data":
            self.send_json(404, {"error": "not found"})
            return
        if path == "/api/stats":
            self.send_json(200, stats_payload())
            return
        if path == "/api/history":
            query = parse_qs(urlparse(self.path).query)
            self.send_json(200, history_page(query))
            return
        if path == "/api/history/stream":
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Connection", "keep-alive")
            self.end_headers()
            listener = queue.Queue()
            with lock:
                clients.append(listener)
            try:
                initial = ("data: " + json.dumps(stats_payload(), ensure_ascii=False) + "\n\n").encode("utf-8")
                self.wfile.write(initial)
                self.wfile.flush()
                while True:
                    try:
                        message = listener.get(timeout=15)
                    except queue.Empty:
                        message = b": keepalive\n\n"
                    self.wfile.write(message)
                    self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                pass
            finally:
                with lock:
                    if listener in clients:
                        clients.remove(listener)
            return
        if path.startswith("/api/"):
            self.send_json(404, {"error": "not found"})
            return
        super().do_GET()

    def do_POST(self):
        path = urlparse(self.path).path
        if path == "/api/share":
            self.create_share()
            return
        if path != "/api/history":
            self.send_json(404, {"error": "not found"})
            return
        length = int(self.headers.get("Content-Length", "0") or 0)
        if length <= 0 or length > MAX_BODY:
            self.send_json(400, {"error": "invalid body"})
            return
        try:
            payload = json.loads(self.rfile.read(length).decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            self.send_json(400, {"error": "invalid json"})
            return
        record = clean_record(payload)
        if record is None:
            self.send_json(400, {"error": "invalid record"})
            return
        with lock:
            history.insert(0, record)
            del history[MAX_RECORDS:]
            save_history(history)
        broadcast()
        self.send_json(201, public_record(record))

    def create_share(self):
        length = int(self.headers.get("Content-Length", "0") or 0)
        if length <= 0 or length > MAX_BODY:
            self.send_json(400, {"error": "invalid body"})
            return
        try:
            payload = json.loads(self.rfile.read(length).decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError):
            self.send_json(400, {"error": "invalid json"})
            return
        params = clean_share(payload)
        if params is None:
            self.send_json(400, {"error": "invalid share"})
            return
        token = store_share(params)
        self.send_json(201, {"id": token})


def main():
    os.chdir(ROOT)
    server = ThreadingHTTPServer((HOST, PORT), Handler)
    print("http://%s:%s/" % (HOST, PORT), flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
