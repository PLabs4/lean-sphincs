#!/usr/bin/env python3
"""Render the leanSPHINCS Automated key-generation performance comparison."""

from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

OUT = Path(__file__).resolve().parent / "leansphincs-automated-keygen.png"
W, H = 2400, 1260

BG = (247, 248, 250)
PANEL = (255, 255, 255)
INK = (24, 28, 32)
MUTED = (91, 100, 110)
GRID = (225, 229, 234)
CURRENT = (48, 61, 74)
BLAKE = (108, 78, 157)
BLAKE3 = (0, 122, 140)
FAST_BG = (243, 239, 255)
FAST_LINE = (177, 157, 232)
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


def pill(draw, x, y, text, fill, text_fill=(255, 255, 255), fnt=None):
    fnt = fnt or font(24, True)
    width = text_width(draw, text, fnt) + 34
    draw.rounded_rectangle((x, y, x + width, y + 46), radius=23, fill=fill)
    center(draw, x, y + 7, width, text, fnt, text_fill)
    return width


def main():
    # Mean wall-clock times in seconds across the recorded runs in results/.
    results = [
        ("1 thread", "Current hashes", 72.214163, CURRENT, False),
        ("1 thread", "Blake2s", 12.452447, BLAKE, False),
        ("1 thread", "Blake3", 10.556101, BLAKE3, False),
        ("14 threads", "Current hashes", 7.139545, CURRENT, False),
        ("14 threads", "Blake2s", 1.236802, BLAKE, False),
        ("14 threads", "Blake3", 1.074244, BLAKE3, True),
    ]
    baseline = results[0][2]

    img = Image.new("RGB", (W, H), BG)
    draw = ImageDraw.Draw(img)

    # Header
    left(draw, 84, 54, "leanSPHINCS Automated Key Generation", font(44, True))
    left(
        draw,
        84,
        114,
        "Performance comparison · average time for one complete key generation · lower is faster",
        font(23),
        MUTED,
    )
    badge = "Automated · b = 18 · 262,144 leaves"
    badge_width = text_width(draw, badge, font(20, True)) + 44
    draw.rounded_rectangle(
        (W - 84 - badge_width, 58, W - 84, 108),
        radius=25,
        fill=(235, 238, 241),
        outline=(205, 211, 218),
        width=2,
    )
    center(draw, W - 84 - badge_width, 72, badge_width, badge, font(20, True), CURRENT)

    # Chart panel
    draw.rounded_rectangle((56, 178, W - 56, 1058), radius=24, fill=PANEL, outline=(211, 216, 222), width=2)
    left(draw, 88, 214, "Average key-generation time", font(30, True))
    left(draw, 88, 258, "Seconds per complete run", font(20), MUTED)

    chart_x = 560
    chart_right = 1900
    chart_top = 322
    chart_bottom = 966
    max_seconds = 80.0

    for tick in (0, 20, 40, 60, 80):
        x = chart_x + int((chart_right - chart_x) * tick / max_seconds)
        draw.line((x, chart_top - 16, x, chart_bottom), fill=GRID, width=2)
        center(draw, x - 35, chart_bottom + 18, 70, str(tick), font(19), MUTED)
    left(draw, chart_x, chart_bottom + 56, "seconds", font(19), MUTED)
    draw.line((chart_x, chart_bottom, chart_right, chart_bottom), fill=(105, 114, 124), width=2)

    row_y = chart_top
    for threads, hash_name, seconds, color, fastest in results:
        if fastest:
            draw.rounded_rectangle(
                (80, row_y - 18, W - 80, row_y + 84),
                radius=16,
                fill=FAST_BG,
                outline=FAST_LINE,
                width=2,
            )

        left(draw, 92, row_y + 2, threads, font(25, True))
        left(draw, 92, row_y + 38, hash_name, font(21), MUTED)

        bar_width = max(14, int((chart_right - chart_x) * seconds / max_seconds))
        draw.rounded_rectangle((chart_x, row_y, chart_x + bar_width, row_y + 62), radius=9, fill=color)

        label_x = chart_x + bar_width + 24
        speedup = baseline / seconds
        if seconds == baseline:
            # Put the longest bar's time inside it so it remains unmistakable at small sizes.
            right(draw, chart_x + bar_width - 22, row_y + 12, f"{seconds:.2f} s", font(32, True), (255, 255, 255))
            pill(draw, label_x, row_y + 8, "baseline", CURRENT)
        else:
            left(draw, label_x, row_y + 8, f"{seconds:.2f} s", font(34, True))
            speed_x = label_x + text_width(draw, f"{seconds:.2f} s", font(34, True)) + 22
            pill(draw, speed_x, row_y + 8, f"{speedup:.2f}× faster", SPEED_BG)
            if fastest:
                fastest_x = speed_x + text_width(draw, f"{speedup:.2f}× faster", font(24, True)) + 56
                pill(draw, fastest_x, row_y + 8, "FASTEST", FASTEST_BG, INK)

        row_y += 108

    # Test conditions, kept to one line under the chart.
    left(
        draw,
        84,
        1104,
        "Apple M4 Pro · 14 logical cores · 48 GiB · macOS 15.7.9 · native Rust release build · mean of recorded complete runs",
        font(20),
        MUTED,
    )
    left(
        draw,
        84,
        1140,
        "Blake2s and Blake3 replace the current hashes and therefore produce different public keys.",
        font(19),
        MUTED,
    )

    img.save(OUT, "PNG")
    print(OUT, img.size)


if __name__ == "__main__":
    main()
