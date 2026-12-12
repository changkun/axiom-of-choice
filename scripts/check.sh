#!/usr/bin/env bash
# The check of the book. It exits non-zero unless every check below passes.
#
#   ./scripts/check.sh               every check, in order
#   ./scripts/check.sh refs text     only the named checks
#
# A rule about a unit applies once PROGRESS.md marks the unit done, a rule about
# its formalization once the unit's line there carries `Lean [x]`.
#
# units     PROGRESS.md has one line per unit, in the order of book/units.toml;
#           the file of a unit that is done exists and has its sections (a
#           chapter: the six headings in order and six exercises of the two
#           kinds; once it is formalized, the seven headings and an exercise of
#           the third kind).
# theorems  every block is numbered within its unit; every theorem carries one
#           choice label, has a statement, and a proof or a proof idea.
# figures   every figure a unit shows exists as SVG and PDF with a source and a
#           caption; every reference to a figure resolves; a unit has at least
#           as many figures as book/units.toml plans for it; every figure is
#           used.
# build     every figure source compiles.
# refs      every reference to a chapter, section, appendix, theorem,
#           definition, example, figure or exercise resolves.
# terms     a term defined in bold with its English name is registered under
#           the unit that defines it; no unit uses a term of a later unit
#           without pointing to that unit.
# text      no placeholder, no note to self, no mark of an unverified claim; the
#           animated explainer pages under site/animation/ name no address
#           outside the site, so they load nothing from elsewhere.
# toc       book/README.md is the table of contents in reading order.
# lean      the libraries AC and ACStrict build, with every file under lean/
#           part of the build; no `sorry` and no declared axiom under lean/;
#           ACStrict imports nothing outside itself; in a formalized unit every
#           theorem has a row in the table of the section Lean 形式化, every
#           declaration a row names exists, and Lean's report of its axioms is
#           the one the row gives; the table of counts in the appendix on Lean
#           is the one these rows give; no declaration a row names rests
#           on an unfinished proof in a library.
set -euo pipefail
cd "$(dirname "$0")/.."

fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }
step() { printf '\n== %s\n' "$*"; }
book() { python3 scripts/book.py check "$1" || fail "$2"; }

check_units() { step "units: one line per unit; a finished unit has its file and sections"; book units "PROGRESS.md and the units disagree"; }
check_theorems() { step "theorems: numbering, choice label, statement, proof or proof idea"; book theorems "a theorem is incomplete"; }
check_figures() { step "figures: every figure of a unit exists, is captioned and is referred to"; book figures "the figures and the units disagree"; }
check_build() {
  step "build: every figure source compiles"
  local out=.cache/check/figures
  /bin/rm -rf "$out"; mkdir -p "$out"
  ./figures/build.sh --check "$out" > "$out.log" 2>&1 || { tail -20 "$out.log"; fail "a figure source does not compile"; }
  printf '%s figures compiled\n' "$(grep -c '^ok ' "$out.log")"
}
check_refs() { step "refs: every cross-reference resolves"; book refs "a cross-reference does not resolve"; }
check_terms() { step "terms: registered terms and notation, nothing used before it is defined"; book terms "the registries and the units disagree"; }
check_text() {
  step "text: no placeholder, no note to self, no unverified mark"
  book text "the text is not clean"
  if grep -nE 'https?:|//[A-Za-z0-9.-]+\.[a-z]{2,}/' site/animation/*.html site/animation/fonts/fonts.css; then fail "an animated explainer page names an address outside the site"; fi
}
check_toc() { step "toc: book/README.md"; book toc "the table of contents is out of date"; }
check_lean() {
  step "lean: the libraries build without sorry or axiom; the declarations the units name exist"
  local src=(lean/AC lean/ACStrict lean/AC.lean lean/ACStrict.lean) f mod root
  git rev-parse --is-inside-work-tree > /dev/null 2>&1 || fail "the lean check needs a git checkout: it lists the tracked files with git"
  if grep -rnw --include='*.lean' -e sorry "${src[@]}"; then fail "the word sorry occurs under lean/"; fi
  if grep -rnE --include='*.lean' '^[[:space:]]*((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]' "${src[@]}"; then fail "an axiom is declared under lean/"; fi
  if grep -rnE --include='*.lean' '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]' lean/ACStrict lean/ACStrict.lean | grep -vE 'import[[:space:]]+ACStrict(\.[A-Za-z0-9_.]+)?[[:space:]]*$'; then fail "ACStrict imports something outside itself"; fi
  # Every file of the repository is part of the build: a file is imported by the
  # file one level up that is named after its directory (AC/Ch06/Zorn.lean by
  # AC/Ch06.lean). Only the files git tracks are looked at.
  while IFS= read -r f; do
    mod=${f#lean/}; mod=${mod%.lean}; mod=${mod//\//.}
    root="lean/$(dirname "${f#lean/}").lean"
    grep -qE "^import ${mod//./\\.}[[:space:]]*$" "$root" 2>/dev/null || fail "$f is not imported by $root"
  done < <(git ls-files 'lean/AC/*.lean' 'lean/ACStrict/*.lean' | sort)
  mkdir -p .cache/check
  (cd lean && lake build) > .cache/check/lake.log 2>&1 || { tail -30 .cache/check/lake.log; fail "lake build fails"; }
  book lean "the formalization and the units disagree"
}

ALL=(units theorems figures build refs terms text toc lean)
[ $# -gt 0 ] && RUN=("$@") || RUN=("${ALL[@]}")
for name in "${RUN[@]}"; do
  case " ${ALL[*]} " in
    *" $name "*) "check_$name" ;;
    *) fail "unknown check: $name (known: ${ALL[*]})" ;;
  esac
done
printf '\nOK: %s\n' "${RUN[*]}"
