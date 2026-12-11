#!/usr/bin/env python3
"""Post-process an SVG written by pdftocairo for the book's pages.

    python3 svgpost.py IN.svg OUT.svg

pdftocairo writes every color as rgb(12.156677%, 13.723755%, 15.684509%),
with small rounding differences between two uses of the same color. This
script

  - maps every fill, stroke, stop-color and flood-color to the nearest color
    of the palette (figures/src/preamble.tex) and writes it as lowercase hex;
  - inserts one <style> element whose only rule is
        @media (prefers-color-scheme: dark) { [fill="#1f2328"] { ... } ... }
    with a rule for each palette color the drawing uses as a fill or a stroke.
    bookkit (pipeline/svg.ts) rewrites exactly this block into the page's
    dark theme when it places the SVG into a page, so the head must stay
    "@media (prefers-color-scheme: dark)" and the block must hold plain rules;
  - keeps the root's width, height and viewBox.

A color farther than TOLERANCE from every palette color is still mapped, with
a warning on stderr: a figure is meant to use the palette only. The script
prints the drawing's natural size in centimetres on stdout.
"""

import math
import re
import sys

# name, light, dark. The order is the order of the rules in <style>.
PALETTE = [
    ("ink", "#1f2328", "#e6edf3"),
    ("mute", "#6e7781", "#9da7b1"),
    ("red", "#d9412b", "#ff8a73"),
    ("teal", "#0e8c95", "#5cc8d1"),
    ("redsoft", "#fbe9e5", "#3a1f1a"),
    ("tealsoft", "#e3f3f4", "#12303a"),
    ("graysoft", "#f0f2f4", "#22272e"),
    # White fills the open rings (instpt). In the dark theme it becomes the
    # page itself: bookkit's dark --bg, which the inline figure and the zoom
    # view both sit on (bookkit/styles/book.css).
    ("white", "#ffffff", "#161616"),
]

# In 0..255 units; pdftocairo's rounding stays below 0.2.
TOLERANCE = 2.0

ATTR = re.compile(r'\b(fill|stroke|stop-color|flood-color)="([^"]*)"')
NAMED = {"black": (0, 0, 0), "white": (255, 255, 255)}


def rgb(hexcolor):
    return tuple(int(hexcolor[i:i + 2], 16) for i in (1, 3, 5))


def parse(value):
    """The color as (r, g, b) in 0..255, or None for none, url(...), and so on."""
    v = value.strip().lower()
    m = re.fullmatch(r"rgb\(\s*([\d.]+)(%?)\s*,\s*([\d.]+)(%?)\s*,\s*([\d.]+)(%?)\s*\)", v)
    if m:
        parts = [(float(m.group(i)), m.group(i + 1)) for i in (1, 3, 5)]
        return tuple(x * 2.55 if pct else x for x, pct in parts)
    if re.fullmatch(r"#[0-9a-f]{6}", v):
        return rgb(v)
    if re.fullmatch(r"#[0-9a-f]{3}", v):
        return tuple(int(c * 2, 16) for c in v[1:])
    return NAMED.get(v)


def nearest(color):
    best = min(PALETTE, key=lambda p: math.dist(color, rgb(p[1])))
    return best, math.dist(color, rgb(best[1]))


def process(svg, name):
    svg = re.sub(r"<style\b[^>]*>.*?</style>\s*", "", svg, flags=re.S)
    used = {"fill": set(), "stroke": set()}
    warned = set()

    def repl(m):
        attr, value = m.group(1), m.group(2)
        color = parse(value)
        if color is None:
            return m.group(0)
        (pname, light, _), d = nearest(color)
        if d > TOLERANCE and value not in warned:
            warned.add(value)
            print(f"svgpost: {name}: {attr}={value} is not a palette color; "
                  f"mapped to {pname} {light} (distance {d:.1f})", file=sys.stderr)
        if attr in used:
            used[attr].add(light)
        return f'{attr}="{light}"'

    svg = ATTR.sub(repl, svg)
    if re.search(r"rgb\(", svg):
        raise SystemExit(f"svgpost: {name}: a color in a form this script does not rewrite remains")

    lines = []
    for _, light, dark in PALETTE:
        for attr in ("fill", "stroke"):
            if light in used[attr]:
                lines.append(f'  [{attr}="{light}"] {{ {attr}: {dark} !important }}')
    style = "<style>\n@media (prefers-color-scheme: dark) {\n" + "\n".join(lines) + "\n}\n</style>\n"

    m = re.search(r"<svg\b[^>]*>\s*", svg)
    if not m:
        raise SystemExit(f"svgpost: {name}: no <svg> element")
    head = m.group(0)
    if "viewBox=" not in head:
        raise SystemExit(f"svgpost: {name}: the root has no viewBox")
    if lines:
        svg = svg[:m.end()] + style + svg[m.end():]
    return svg, head


def size_cm(head):
    def length(attr):
        m = re.search(attr + r'="([\d.]+)(pt|px)?"', head)
        if not m:
            return None
        k = 2.54 / 72 if m.group(2) in (None, "pt") else 2.54 / 96
        return float(m.group(1)) * k
    return length("width"), length("height")


def main():
    if len(sys.argv) != 3:
        raise SystemExit(__doc__.strip().splitlines()[2].strip())
    src, dst = sys.argv[1], sys.argv[2]
    with open(src, encoding="utf-8") as f:
        svg = f.read()
    name = re.sub(r"(\.raw)?\.svg$", "", src.rsplit("/", 1)[-1])
    out, head = process(svg, name)
    with open(dst, "w", encoding="utf-8") as f:
        f.write(out)
    w, h = size_cm(head)
    if w is not None and h is not None:
        print(f"{w:.1f} x {h:.1f} cm")


if __name__ == "__main__":
    main()
