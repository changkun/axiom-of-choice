# Figures

Every figure of the book is a TikZ picture compiled to PDF and SVG. The site
places the SVG into the page; the PDF is there for print.

## Building

```
figures/build.sh                 # every figure, into figures/pdf and figures/svg
figures/build.sh ch01-product    # only the named figures
figures/build.sh --check DIR     # every figure into DIR; figures/ is not touched
```

`--check` exits with status 1 if a generator fails or a figure does not
compile; the repository check calls it with a directory of its own. A full
build (no names, no `--check`) also deletes outputs in `pdf/` and `svg/`
whose source is gone. `FIG_JOBS` sets how many figures compile at once
(default: the number of CPUs).

Tools: `tectonic` (XeTeX; it fetches TeX packages on first use and caches
them, so the first build needs the network), `pdftocairo` from Poppler,
`dot` from Graphviz, and `python3` 3.11 or later (standard library only).

For a figure, the build runs `tectonic -X compile` with the working
directory `src/` (so `\input{preamble.tex}` resolves), then
`pdftocairo -svg`, then `tools/svgpost.py`, and copies the PDF and the
post-processed SVG into place only when all three steps succeeded. A missing
glyph counts as a failure, although tectonic itself exits 0 on it. Each
built figure is reported with its natural size in centimetres.

To look at a figure while drawing it:

```
rsvg-convert -z 3 -b white figures/svg/NAME.svg -o /tmp/NAME.png
```

## Layout

| Path | Content |
| --- | --- |
| `src/preamble.tex` | Palette and styles shared by every figure |
| `src/NAME.tex` | A figure drawn by hand |
| `data/NAME.toml` | A figure described by data: a relation graph or a timeline |
| `tools/relgraph.py` | Generator for relation graphs (Graphviz layout) |
| `tools/timeline.py` | Generator for timelines |
| `tools/svgpost.py` | SVG post-processing: palette colors and the dark theme |
| `gen/NAME.tex` | Generated sources; not tracked, rewritten by every build |
| `pdf/NAME.pdf`, `svg/NAME.svg` | The outputs, committed with their sources |
| `en/` | The English figures: `strings.tsv` and the drawings compiled from it into `en/svg/` and `en/pdf/` (`docs/en/FIGURES.md`) |

`NAME` is the figure's name in the chapter text, such as `ch01-product`, and
is a contract with the chapter: the text embeds `figures/svg/NAME.svg`. A
name must not exist both in `src/` and in `data/`.

## Color convention

The palette is defined in `src/preamble.tex`; a figure uses no other color.

- Vermilion (`acred`): a selection made without a rule, the step that needs
  the axiom of choice in the general statement, even when the drawn example
  is finite. Drawn dashed (`pick`), its points are squares (`pickpt`).
- Teal (`acteal`): what a rule or a formula determines. Drawn solid
  (`rule`), its points are filled circles (`rulept`).
- Ink (`acink`): everything else. An element taken by existential
  instantiation inside a ZF proof (finitely many picks, no axiom of choice)
  is an open ring in ink (`instpt`).
- Gray (`acmute`) for secondary lines and notes. Relation graphs use ink and
  gray only, since vermilion and teal would claim a meaning there.

Color is never the only cue: line style and point shape repeat it, so a
figure reads in black and white.

Other styles in the preamble: `pt` (an ink point), `setbox`, `tealbox`,
`redbox`, `graybox` (containers), `note` (a gray footnote-size remark), `hl`
(a heavy line), `mute`, `tealtext`, `redtext`; `relnode`, `relnote`,
`relmain`, `relfull`, `relidea` for relation graphs and `tlaxis` for
timelines.

Text is `\small` by default and never smaller than `\footnotesize`. A figure's
natural width should be 8 to 12 cm: the site shows a figure at most at its
natural width, where `\small` comes out at about 12 px. Taller is better than
wider. Labels are plain declarative Chinese, without dashes; names of people
in Latin script.

## Adding a figure drawn by hand

1. Create `src/NAME.tex`:

   ```latex
   % What the figure shows, in one or two sentences.
   \input{preamble.tex}
   \begin{document}
   \begin{tikzpicture}
   ...
   \end{tikzpicture}
   \end{document}
   ```

2. Run `figures/build.sh NAME`, convert the SVG to PNG and look at it. Fix
   every overlap, clipped label, and label lying on a line.
3. Commit the source with `pdf/NAME.pdf` and `svg/NAME.svg`.

New styles go into `src/preamble.tex`. Do not rename or recolor the existing
ones: other figures depend on them.

## SVG post-processing

pdftocairo writes colors as `rgb(12.156677%, ...)`, with small rounding
differences between uses of the same color. `tools/svgpost.py` maps every
fill and stroke to the nearest palette color, writes it as lowercase hex, and
inserts one `<style>` element:

```
@media (prefers-color-scheme: dark) {
  [fill="#1f2328"] { fill: #e6edf3 !important }
  ...
}
```

with a rule for each palette color the drawing uses. bookkit
(`pipeline/svg.ts`) rewrites exactly this block into the page's dark theme
when it places the SVG into a page. The dark counterparts:

| Light | Dark | Use |
| --- | --- | --- |
| `#1F2328` | `#E6EDF3` | ink |
| `#6E7781` | `#9DA7B1` | gray |
| `#D9412B` | `#FF8A73` | vermilion |
| `#0E8C95` | `#5CC8D1` | teal |
| `#FBE9E5` | `#3A1F1A` | vermilion fill |
| `#E3F3F4` | `#12303A` | teal fill |
| `#F0F2F4` | `#22272E` | gray fill |
| `#FFFFFF` | `#161616` | inside of open rings: bookkit's dark page background |

A color far from every palette color is mapped as well, with a warning; such
colors come from opacity or mixes like `acteal!30`, which a figure should not
use. The root keeps its `width`, `height` (in pt) and `viewBox`.

## Relation graphs

A relation graph is `data/NAME.toml` with `kind = "relgraph"`.
`tools/relgraph.py` typesets every label once with the preamble to learn its
size, gives nodes of exactly those sizes to `dot`, reads back the node
centres and edge splines (`dot -Tjson`), and writes `gen/NAME.tex`, which
draws everything with the preamble's styles. dot only lays out; its own
rendering is not used. The same generator serves every chapter; only the
data file differs.

```toml
kind = "relgraph"

[graph]            # optional
nodesep = 0.8      # cm between neighbouring nodes of a row
ranksep = 0.75     # cm between rows
rankdir = "TB"     # dot's rankdir
legend = true      # a legend for the line styles used

[legend]           # optional: the legend's wording; the defaults are
main = '...'       # in tools/relgraph.py (LEGEND)
full = '...'
idea = '...'

[[node]]
id = "SQ"          # letters, digits, _; used by the edges
label = '$X\times X\approx X$'  # TeX; shown in the box
theorem = "6.5"    # optional; shown as (6.5) under the label
rank = 1           # optional row, 0 at the top

[[edge]]
from = "SQ"
to = "WO"
proof = "full"     # "full": proved in the chapter; "idea": idea and a reference
main = false       # optional: part of the main cycle, drawn heavier
note = '...'       # optional: a remark placed beside the edge
```

Line styles: `main` heavy ink, `full` ink, `idea` dashed gray. Two edges
between the same nodes in opposite directions with the same style are drawn
as one double-headed arrow; with different styles they stay two arrows.

Layout: if every node has a `rank`, the rows follow the data exactly: nodes
of one rank form a row, left to right in the order of the data file, and dot
only places them horizontally and routes the edges. Without ranks, dot ranks
the nodes itself. Edge notes take room in the layout, so they do not overlap
the graph. The generator stops with an error on an unknown or duplicate id,
a duplicate edge, or a `proof` value other than `full` or `idea`.

Write TeX in TOML literal strings (`'...'`): in `"..."` a backslash starts
an escape, and `"\kappa"` is a TOML error.

## Timelines

A timeline is `data/NAME.toml` with `kind = "timeline"`:

```toml
kind = "timeline"

[timeline]         # optional
unit = 0.1         # cm per year
min_gap = 0.58     # cm; rows never come closer
max_gap = 1.3      # cm; a longer interval is drawn shortened, with a break in the axis

[[event]]
year = 1924
person = "Tarski"
label = '$\kappa\cdot\kappa=\kappa$'  # TeX; may be empty
```

The year column, the person column and the label column are separated by
fixed gutters; the person column is as wide as the widest name.

The events may stand in any order: the figure sorts them by year, and
events of the same year keep the file's order and share one year label.
Adding, removing or re-dating an entry needs no change anywhere else.

## Reproducibility

`build.sh` sets `SOURCE_DATE_EPOCH`, so a rebuild with the same tools writes
byte-identical PDFs and SVGs, and the graph coordinates are rounded. The
outputs still change when a tool changes: the tectonic bundle (fonts,
packages), the Poppler and cairo versions behind pdftocairo, and the Graphviz
version for relation graphs.
