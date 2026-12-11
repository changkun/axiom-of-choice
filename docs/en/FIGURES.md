# English figures

The figures of the book are TikZ sources in `figures/src/` and data files in `figures/data/`
(relation graphs and timelines, drawn by `figures/tools/relgraph.py` and `timeline.py`). Nearly
all of them carry Chinese words. The English edition shows the same drawings with English words,
compiled from the same sources, so that a change to a Chinese figure carries over by running one
command again.

## The route

1. **The table of strings.** `figures/en/strings.tsv` holds, per figure, each Chinese string as it
   stands in the source and its English. `python3 tools/en/figures.py strings <name>... | --all`
   adds the strings of figures to the table with an empty English cell and keeps the English
   already written. A string is the whole content of the innermost `{...}` group of the TikZ
   source that holds Chinese text itself (`{$\sigma_{\min}$ 成立}` is one string, formula
   included), a string value of a data file, or a legend line of `relgraph.py` (figure name
   `relgraph`, shared by every relation graph).
2. **The English.** Each English cell replaces its Chinese string exactly, TeX included: keep the
   formulas and commands, change the line breaks (`\\`) where English needs other ones, write no
   Chinese. The words follow the glossary and the page's caption: a label "bound" in the drawing
   is "bound" in the caption. Labels stay plain declarative English without dashes, `\small` by
   default, names of people in Latin letters.
3. **Compiling.** `python3 tools/en/figures.py build <name>...` writes `figures/en/src/<name>.tex`
   (for a data figure `figures/en/data/<name>.toml` and `figures/en/gen/<name>.tex`) and compiles
   it with the book's own `figures/build.sh --one` into `figures/en/pdf/` and `figures/en/svg/`:
   the same preamble and palette, tectonic, pdftocairo, `svgpost.py`, and a failure on a missing
   glyph. It refuses a figure with a string still without English or with Chinese left after the
   table is applied. `make figures-en` compiles every figure whose strings are all in English.
4. **Looking.** `python3 tools/en/figures.py png <name>` renders the SVG at 3x to
   `.cache/en/figures/<name>.png`. English is longer than Chinese: look for labels that overlap a
   line, a point or another label, or leave the drawing. Where a label does not fit, shorten the
   English, or break it into lines with `\\` inside a node that has `align`; never move a
   coordinate in the source (the Chinese drawing is not edited).
5. **The pages.** An English page embeds `../figures/en/svg/<name>.svg` once that file exists, and
   the Chinese drawing until then; `tools/en/parity.py` holds it to that. The caption is the
   page's text and is translated with the page.

`figures/en/src/`, `figures/en/data/` and `figures/en/gen/` are written by `build` from the
Chinese source and the table, every time; the table and the outputs in `figures/en/svg/` and
`figures/en/pdf/` are what is kept. `python3 tools/en/figures.py status` counts the figures compiled in English, those ready to
compile, and those with strings still missing, and lists rows whose Chinese string the source no
longer has (after a change to a Chinese figure: write the new string's English, delete the row).

Nothing English is written into `figures/src`, `figures/svg` or `figures/pdf`: the book's checks
read those directories and would count an English file as a figure of its own.

