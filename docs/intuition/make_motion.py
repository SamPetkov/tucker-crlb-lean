"""Run python make_motion.py with Pillow installed to write motion.gif here.

A curve through the tensor in Proposition 4.5. Indices start at zero.
"""
from functools import lru_cache
from math import cos, pi
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

WIDTH, HEIGHT, SCALE = 840, 420, 2
NAVY, TEXT, MUTED, GRID = "#0B192B", "#FFF4DB", "#B1C6D9", "#2B435B"
TEAL, GOLD, CORAL = "#49DBCA", "#FFCA62", "#FF856E"


@lru_cache(None)
def font(size, style):
    faces = {"normal": ("segoeui.ttf", "DejaVuSans.ttf"),
             "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
             "mono": ("consola.ttf", "DejaVuSansMono.ttf")}
    for name in faces[style]:
        try:
            return ImageFont.truetype(name, size * SCALE)
        except OSError:
            pass
    return ImageFont.load_default(size=size * SCALE)


def xy(x, y):
    return round(x * SCALE), round(y * SCALE)


def label(x, y, string, size=18, color=TEXT, style="normal", anchor="mm"):
    draw.text(xy(x, y), string, fill=color, font=font(size, style), anchor=anchor)


def line(points, color=GRID, width=1):
    draw.line([xy(x, y) for x, y in points], fill=color, width=round(width * SCALE),
              joint="curve")


def dot(x, y, radius, color):
    draw.ellipse([xy(x - radius, y - radius), xy(x + radius, y + radius)], fill=color)


def box(x1, y1, x2, y2, color, radius=4):
    draw.rounded_rectangle([xy(x1, y1), xy(x2, y2)], radius * SCALE, fill=color)



def tensor(t):
    # (e0 + t e2) x e0 x (e0 + t e1) + e1 x e1 x e1, where x is
    # the outer product. The two factors in each mode stay independent.
    a, b, c = (1, 0, t), (1, 0, 0), (1, t, 0)
    values = {(i, j, k): a[i] * b[j] * c[k] + int(i == j == k == 1)
              for i in range(3) for j in range(3) for k in range(3)}
    assert values[0, 0, 1] == values[2, 0, 0] == t
    assert values[2, 0, 1] == t * t
    assert all(v == 0 for (i, j, k), v in values.items() if k == 2)
    return values


def slices(t):
    entries = tensor(t)
    for k in (0, 1):
        left = 31 + 204 * k
        label(left + 86, 96, f"Slice  k = {k}", 18, MUTED)
        for i in range(3):
            for j in range(3):
                x, y = left + 59 * j, 119 + 59 * i
                value = entries[i, j, k]
                if (i, j, k) == (2, 0, 1):
                    color, ink = GOLD, NAVY
                elif (i, j, k) in [(0, 0, 1), (2, 0, 0)]:
                    color, ink = TEAL, NAVY
                elif value:
                    color, ink = "#36516B", TEXT
                else:
                    color, ink = "#152C42", "#7F99AD"
                box(x, y, x + 54, y + 54, color, 6)
                if ink == NAVY:
                    string = f"{value:.2f}"
                else:
                    string = str(int(value))
                label(x + 27, y + 27, string, 17, ink, "mono")
    label(219, 318, "Slice  k = 2  is all zeros", 17, MUTED)


def parabola(t):
    cx, base, span, scale = 630, 282, 151, 143
    label(cx, 96, "Target entry  (2, 0, 1)", 18, GOLD, "bold")
    for v in (0.5, 1):
        y = base - scale * v
        line([(cx - span, y), (cx + span, y)])
        label(cx - span - 10, y, f"{v:g}", 16, MUTED, "mono", "rm")
    line([(cx, base + 5), (cx, 124)])
    for i in (-1, 0, 1):
        label(cx + i * span, 306, str(i), 17, TEAL, "mono")
    label(805, 306, "t", 18, TEAL, "bold")
    line([(cx - span - 8, base), (cx + span + 8, base)], CORAL, 2)
    line([(cx + span * x / 100, base - scale * (x / 100) ** 2)
          for x in range(-100, 101)], GOLD, 3)
    x, y = cx + span * t, base - scale * t ** 2
    line([(x, base), (x, y)], TEAL, 2)
    dot(x, base, 5, TEAL)
    dot(x, y, 11, NAVY)
    dot(x, y, 7, GOLD)
    label(cx, 246, "Tangent at zero", 16, CORAL)


def frame(phase):
    global draw
    canvas = Image.new("RGB", (WIDTH * SCALE, HEIGHT * SCALE), NAVY)
    draw = ImageDraw.Draw(canvas)
    t = round(cos(2 * pi * phase), 7) + 0.0
    label(30, 39, "A rank (2, 2, 2) tensor", 26, TEXT, "bold", "lm")
    label(555, 40, f"t = {t:5.2f}", 22, TEAL, "mono")
    label(735, 40, f"t² = {t*t:4.2f}", 22, GOLD, "mono")
    line([(30, 68), (810, 68)])
    slices(t)
    parabola(t)
    line([(30, 348), (810, 348)])
    n = 27
    bound = 1 / (2 * n / 27 + 2 * n * (n - 1) / 729)
    assert abs(bound - 27 / 106) < 1e-12
    label(30, 370, "Variance at t = 0", 18, TEXT, "bold", "lm")
    label(30, 394, "n = 27  ·  σ = 1", 16, MUTED, "normal", "lm")
    label(353, 381, "First-order bound    0", 18, CORAL)
    label(650, 381, "Globally unbiased    ≥ 27/106", 18, GOLD, "bold")

    return canvas.resize((WIDTH, HEIGHT), Image.Resampling.LANCZOS)


def main():
    # A shared palette keeps lettering stable across the entire loop.
    samples = [frame(i / 8) for i in range(5)]
    strip = Image.new("RGB", (WIDTH, HEIGHT * len(samples)))
    for i, sample in enumerate(samples):
        strip.paste(sample, (0, i * HEIGHT))
    palette = strip.quantize(colors=192)
    count = 84
    frames = [frame(i / count).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(count)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=80, loop=0, disposal=1)


if __name__ == "__main__":
    main()
