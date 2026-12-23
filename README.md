# The Axiom of Choice

Equivalents, Consequences, and Independence

The axiom of choice says that, given any collection of nonempty sets, one element can be chosen
from each of them at once. This book asks where mathematics needs the axiom, where it does not,
and why. It proves which statements are equivalent to the axiom and follows the theorems of
algebra, analysis, topology, and logic that depend on it. It also explains how the axiom is shown
to be independent of the other axioms of set theory. The title of every theorem names the choice
principle its proof needs. A Lean 4 formalization accompanies the theorems, with proofs where the
libraries allow them and statements where they do not.

The book is written in Chinese and has an English edition translated from it. Both are published
at https://changkun.de/axiom-of-choice/, the English edition under
https://changkun.de/axiom-of-choice/en/.

## Structure

Ten parts, each opening with a short introduction, hold six sections of preliminaries and 46
chapters; eleven appendices follow.

| Part | Subject | Units |
| --- | --- | --- |
| 0 | Preliminaries | Sections 0.1 to 0.6 |
| 1 | The statement and history of the axiom of choice | Chapters 1 to 4 |
| 2 | Equivalents and weak choice principles | Chapters 5 to 7 |
| 3 | Consequences of the axiom of choice | Chapters 8 to 14 |
| 4 | Consistency and independence | Chapters 15 to 19 |
| 5 | Set theory and analysis without the axiom of choice | Chapters 20 to 26 |
| 6 | Absoluteness, conservativity, and reverse mathematics | Chapters 27 to 29 |
| 7 | The axiom of choice in other foundations | Chapters 30 to 34 |
| 8 | Questions in the philosophy of mathematics | Chapters 35 to 39 |
| 9 | Connections with other disciplines | Chapters 40 to 46 |

The first five appendices hold the implication diagrams, a table of models, the choice principles
that common theorems need, common misconceptions, and open problems. The other six are a
chronology, the glossary, the table of notation, the notes on Lean, the chapter dependency
diagram, and a reading list.

## Layout

| Path | Content |
| --- | --- |
| `book/` | The Chinese text: `secNN.md` for the sections of Part 0, `chNN.md` for the chapters, `appNN.md` for the appendices, `partN.md` for the opening pages of the parts, and `README.md`, the table of contents |
| `book/units.toml` | The units in reading order, with the figures planned for each |
| `book/terms.toml`, `notation.toml` | The registers of terms and notation, each entry with the unit that defines it; the checks hold the text to them, and the English glossary is generated from them |
| `book/implications.toml` | The implications between choice principles that the units prove, each with the theorem that states it |
| `en/` | The English edition: one page per unit, with the file name of its Chinese page |
| `figures/` | TikZ sources (`src/`), the data of the generated relation graphs and timelines (`data/`), the compiled SVG and PDF files (`svg/`, `pdf/`), and the build script with its tools; `figures/README.md` describes them |
| `figures/en/` | `strings.tsv`, the English of every Chinese string in the figures, and the English figures compiled from it |
| `lean/` | The Lean 4 formalization: the library `AC`, built on Mathlib and Foundation, and the library `ACStrict`, which depends on the Lean core alone |
| `scripts/` | `check.sh`, the repository check; `book.py`, the checks and reports behind it; `unit.sh`, what to reread before working on a unit (the figures planned for it and what the other units say about it); `sheet.sh`, contact sheets of a unit's figures |
| `docs/en/` | The rules of the English edition: `STYLE.md`, `FIGURES.md`, the tables of fixed words, titles and term forms, and `GLOSSARY.en.md`, generated from the registers |
| `tools/en/` | The tools of the English edition: `parity.py` (an English page against its Chinese page), `check_text.py` (the English text), `figures.py` (the English figures), and `titles.py`, `glossary.py`, `app07.py`, which write the generated files |
| `site/`, `book.config.ts` | The landing pages, the cover, and the configuration of the website |
| `site/animation/` | The animated explainer pages that Chapters 1 and 6 link to, one for each edition, and the fonts they use; the build writes them to `animation/` and `en/animation/` of the site |
| `AGENTS.md` | The conventions of the book, in Chinese: the form of a unit, labels, proofs, formalization, figures, history and citations, terms and notation, style, commits |
| `PROGRESS.md` | One line per unit: finished, and formalized |

## Reading the formalization

Each section and chapter has a section "Lean formalization". Its table gives every theorem,
lemma, proposition, and corollary one of three forms:

- Proved: a `theorem` that Lean checks.
- Stated only: a `def ... : Prop` that writes the statement down without asserting it. The proof
  needs more than the libraries provide.
- A mathematical statement only, without a Lean declaration. The libraries lack the definitions
  the statement needs (provability in ZF, models of set theory, forcing).

No `sorry` and no declared `axiom` occur under `lean/`.

Lean can report the axioms a proof depends on; its built-in axiom of choice appears there as
`Classical.choice`. Mathlib uses that axiom throughout, so in `AC` a report that contains
`Classical.choice` says nothing about whether a theorem needs choice. `ACStrict` takes excluded
middle as a hypothesis and fixes the axiom report of each of its theorems with `#guard_msgs`.
There, a report without `Classical.choice` shows that the proof does not use Lean's axiom of
choice. This is strong evidence that the theorem is provable in ZF, though it is no formal proof
of that.

The section "Lean formalization" of Chapter 1 explains how to read the statements and the
reports. The appendix "Notes on Lean" (Appendix 9) explains how the code is organized, which
versions it uses, and how to see the axioms a proof depends on.

## Building the Lean code

The Lean toolchain is pinned in `lean/lean-toolchain`, Mathlib and Foundation in
`lean/lakefile.toml`, and the exact commits of every dependency in `lean/lake-manifest.json`.
With [elan](https://github.com/leanprover/elan) installed, which selects the pinned toolchain:

```bash
git clone https://github.com/changkun/axiom-of-choice
cd axiom-of-choice/lean
lake exe cache get    # Mathlib's prebuilt files
lake build            # the libraries ACStrict and AC; Foundation and the book's code compile locally
lake build ACStrict   # only the library that depends on the Lean core alone
```

Do not run `lake update`: it updates the recorded dependencies and may change the versions the
tables of the book are stated for.

## Checking

```bash
./scripts/check.sh               # every check
./scripts/check.sh lean          # only the named checks: units theorems figures build refs terms text toc lean
python3 scripts/book.py try 6    # the checks on one unit (6 is Chapter 6, 0.5 Section 0.5, A9 Appendix 9);
                                 # for a section or chapter this asks Lean too: build the libraries first
```

For every unit that `PROGRESS.md` marks as finished, the check verifies:

- the form of the text, and that no placeholder is left;
- the numbering and the choice label of every theorem;
- the figures and their captions, the cross-references, and the registered terms and notation.

It also compiles every figure, and checks that `book/README.md` is the table of contents and that
the animated explainer pages name no address outside the site.

For the formalization, the check does the following:

- It builds the two libraries, and refuses `sorry` and declared axioms under `lean/`.
- It requires that `ACStrict` imports nothing outside itself and that every Lean file is part of
  the build.
- It asks Lean whether each declaration a table names exists and depends on the axioms the table
  gives.
- It compares the table of counts in the appendix on Lean with the tables of the units
  (`python3 scripts/book.py leantable` brings the table of counts up to date).

The checks need Python 3.11 or later, `tectonic`, `pdftocairo` from Poppler, Graphviz, and Lean
through elan. The Lean check also needs a git checkout, because it lists the Lean files with git.
Run `lake exe cache get` in `lean/` before the first check, so that Mathlib is not compiled
locally.

The English edition has checks of its own:

```bash
python3 tools/en/parity.py ch06              # en/ch06.md against book/ch06.md; no argument: every page
python3 tools/en/check_text.py en/ch06.md    # the English text
```

A change to a Chinese page is carried into its English page, after which `parity.py` reports no
error. A changed string in a figure needs its English row in `figures/en/strings.tsv`.

## Figures and website

```bash
make figures      # compile every figure into figures/svg and figures/pdf (./figures/build.sh NAME for one)
make figures-en   # compile the English figures into figures/en/svg and figures/en/pdf
```

The website is built by [bookkit](https://github.com/changkun/bookkit), checked out beside this
repository (`../bookkit`, at the commit `book.config.ts` names, with `npm ci` run in it), with
Node.js 24.2 or later. The Chinese edition is at the root of the site and the English edition
under `en/`.

```bash
make dev          # build the working tree, serve http://localhost:4400, rebuild on change
make site         # build _site/ from the last commit
make sitecheck    # load every page in a browser, sweep the widths, test the fixed header
```

`make sitecheck` loads the pages in a headless Chromium: the one Playwright caches, or the one
`CHROME` names. `make deploy` checks the last commit, builds the site from it, and checks the
site. It then pushes the commit to `main` on GitHub and publishes the site.

## Errors

Errors in the mathematics, the history, the citations, the English, or the code can be reported
as an issue at https://github.com/changkun/axiom-of-choice/issues, naming the page and the place.

## License

These are under CC BY-NC-SA 4.0 (`LICENSE-TEXT`):

- the text of the book: `book/`, `en/`, and the landing pages `site/index.md` and
  `site/index.en.md`;
- its figures: `figures/src/`, `figures/data/`, `figures/svg/`, `figures/pdf/`, `figures/en/`;
- its animated explainer pages: `site/animation/zh.html`, `site/animation/en.html`;
- the rules of its writing and translation: `AGENTS.md`, `docs/`.

The fonts under `site/animation/fonts/` are under the SIL Open Font License 1.1, with their
license files beside them. Everything else, including the Lean formalization, the scripts, the
tools, the figure build, and the site configuration, is under the MIT License (`LICENSE`).
