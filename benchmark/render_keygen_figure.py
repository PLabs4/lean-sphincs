#!/usr/bin/env python3
"""Render the leanSPHINCS Automated key-generation performance comparison."""

from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "automated-pq-wallet-generation.png"
LOGOS = {
    "ethereum": ROOT / "logos" / "ethereum.png",
    "zcash": ROOT / "logos" / "zcash.png",
}
W, H = 2400, 1120

BG = (247, 248, 250)
PANEL = (255, 255, 255)
INK = (24, 28, 32)
MUTED = (91, 100, 110)
GRID = (225, 229, 234)
CURRENT = (48, 61, 74)
SPLIT = (176, 92, 36)
FAST_BG = (255, 246, 230)
FAST_LINE = (232, 184, 110)
SPEED_BG = (22, 128, 92)
FASTEST_BG = (255, 176, 32)

REG = "/System/Library/Fonts/Supplemental/Arial.ttf"
BOLD = "/System/Library/Fonts/Supplemental/Arial Bold.ttf"


def font(size, bold=False):
    return ImageFont.truetype(BOLD if bold else REG, size)


def text_width(draw, text, fnt):
    box = draw.textbbox((0, 0), text, font=fnt)
    return box[2] - box[0]


def left(draw, x, y, text, fnt, fill=INK):
    draw.text((x, y), text, font=fnt, fill=fill)


def center(draw, x, y, width, text, fnt, fill=INK):
    draw.text((x + (width - text_width(draw, text, fnt)) / 2, y), text, font=fnt, fill=fill)


def right(draw, x_right, y, text, fnt, fill=INK):
    draw.text((x_right - text_width(draw, text, fnt), y), text, font=fnt, fill=fill)


def logo(path, size):
    image = Image.open(path).convert("RGBA").resize((size, size), Image.Resampling.LANCZOS)
    mask = Image.new("L", (size, size), 0)
    ImageDraw.Draw(mask).rounded_rectangle((0, 0, size - 1, size - 1), radius=size // 5, fill=255)
    image.putalpha(mask)
    return image


def pill(draw, x, y, text, fill, text_fill=(255, 255, 255), fnt=None):
    fnt = fnt or font(24, True)
    width = text_width(draw, text, fnt) + 34
    draw.rounded_rectangle((x, y, x + width, y + 46), radius=23, fill=fill)
    center(draw, x, y + 7, width, text, fnt, text_fill)
    return width


def main():
    # Mean wall-clock times in seconds from the two hash-pair runs.
    results = [
        ("1 thread", "SHAKE256 + Keccak-256", 69.562759, CURRENT, False, "ethereum"),
        ("1 thread", "Blake2b + Blake2s", 12.960506, SPLIT, False, "zcash"),
        ("14 threads", "SHAKE256 + Keccak-256", 6.894667, CURRENT, False, "ethereum"),
        ("14 threads", "Blake2b + Blake2s", 1.171448, SPLIT, True, "zcash"),
    ]
    baseline = results[0][2]

    img = Image.new("RGB", (W, H), BG)
    draw = ImageDraw.Draw(img)

    left(draw, 84, 42, "Automated PQ wallet generation benchmark", font(42, True))
    left(draw, 84, 98, "leanSPHINCS-based", font(28, True), MUTED)
    left(
        draw,
        84,
        142,
        "Performance comparison · average time for one complete key generation · lower is faster",
        font(23),
        MUTED,
    )

    eth = logo(LOGOS["ethereum"], 44)
    zec = logo(LOGOS["zcash"], 44)
    img.paste(eth, (W - 520, 52), eth)
    left(draw, W - 466, 60, "Ethereum", font(22, True))
    img.paste(zec, (W - 300, 52), zec)
    left(draw, W - 246, 60, "Zcash", font(22, True))

    badge = "Automated · b = 18 · 262,144 leaves"
    badge_width = text_width(draw, badge, font(20, True)) + 44
    draw.rounded_rectangle(
        (W - 84 - badge_width, 112, W - 84, 162),
        radius=25,
        fill=(235, 238, 241),
        outline=(205, 211, 218),
        width=2,
    )
    center(draw, W - 84 - badge_width, 126, badge_width, badge, font(20, True), CURRENT)

    draw.rounded_rectangle((56, 198, W - 56, 940), radius=24, fill=PANEL, outline=(211, 216, 222), width=2)
    left(draw, 88, 230, "Average key-generation time", font(30, True))
    left(draw, 88, 274, "Seconds per complete run", font(20), MUTED)

    chart_x = 680
    chart_right = 1900
    chart_top = 350
    chart_bottom = 860
    max_seconds = 80.0

    for tick in (0, 20, 40, 60, 80):
        x = chart_x + int((chart_right - chart_x) * tick / max_seconds)
        draw.line((x, chart_top - 16, x, chart_bottom), fill=GRID, width=2)
        center(draw, x - 35, chart_bottom + 18, 70, str(tick), font(19), MUTED)
    left(draw, chart_x, chart_bottom + 48, "seconds", font(19), MUTED)
    draw.line((chart_x, chart_bottom, chart_right, chart_bottom), fill=(105, 114, 124), width=2)

    row_y = chart_top
    marks = {name: logo(path, 52) for name, path in LOGOS.items()}
    for threads, hash_name, seconds, color, fastest, mark in results:
        if fastest:
            draw.rounded_rectangle(
                (80, row_y - 16, W - 80, row_y + 82),
                radius=16,
                fill=FAST_BG,
                outline=FAST_LINE,
                width=2,
            )

        img.paste(marks[mark], (92, row_y + 5), marks[mark])
        left(draw, 158, row_y + 2, threads, font(25, True))
        left(draw, 158, row_y + 38, hash_name, font(21), MUTED)

        bar_width = max(14, int((chart_right - chart_x) * seconds / max_seconds))
        draw.rounded_rectangle((chart_x, row_y, chart_x + bar_width, row_y + 62), radius=9, fill=color)

        label_x = chart_x + bar_width + 24
        speedup = baseline / seconds
        if seconds == baseline:
            right(draw, chart_x + bar_width - 22, row_y + 12, f"{seconds:.2f} s", font(32, True), (255, 255, 255))
            pill(draw, label_x, row_y + 8, "baseline", CURRENT)
        else:
            left(draw, label_x, row_y + 8, f"{seconds:.2f} s", font(34, True))
            speed_x = label_x + text_width(draw, f"{seconds:.2f} s", font(34, True)) + 22
            pill(draw, speed_x, row_y + 8, f"{speedup:.2f}× faster", SPEED_BG)
            if fastest:
                fastest_x = speed_x + text_width(draw, f"{speedup:.2f}× faster", font(24, True)) + 56
                pill(draw, fastest_x, row_y + 8, "FASTEST", FASTEST_BG, INK)

        row_y += 112

    left(
        draw,
        84,
        980,
        "Apple M4 Pro · 14 logical cores · 48 GiB · macOS 15.7.9 · native Rust release build · mean of recorded complete runs",
        font(20),
        MUTED,
    )
    left(
        draw,
        84,
        1016,
        "Blake2b + Blake2s replaces SHAKE256 + Keccak-256 and therefore produces a different public key.",
        font(19),
        MUTED,
    )

    img.save(OUT, "PNG")
    print(OUT, img.size)


if __name__ == "__main__":
    main()
