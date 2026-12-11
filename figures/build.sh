#!/usr/bin/env bash
# Build the figures of the book (figures/README.md explains the layout).
#
#   figures/build.sh                build every figure into figures/pdf and figures/svg
#   figures/build.sh NAME...        build only the named figures
#   figures/build.sh --check DIR    build every figure into DIR/pdf and DIR/svg and
#                                   leave figures/ untouched; exit 1 if a generator
#                                   or a figure fails
#
# A figure is src/NAME.tex, or data/NAME.toml turned into gen/NAME.tex by the
# generator its `kind` names (tools/KIND.py). Per figure: tectonic to PDF,
# pdftocairo -svg, tools/svgpost.py. A full build also removes outputs whose
# source is gone. FIG_JOBS sets the number of parallel compilations.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
src=$here/src
tools=$here/tools

# The date written into every PDF, fixed so that a rebuild writes the same bytes.
export SOURCE_DATE_EPOCH=1767225600 # 2026-01-01T00:00:00Z

# Internal: build one figure. Called through xargs by the main part below.
if [[ ${1:-} == --one ]]; then
  tex=$2 out=$3
  name=$(basename "$tex" .tex)
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/fig-$name.XXXXXX")
  trap 'rm -rf "$tmp"' EXIT
  log=$tmp/tectonic.out
  fail() {
    {
      printf 'FAIL %s: %s\n' "$name" "$1"
      if [[ $1 != tectonic && $1 != "missing character" ]]; then
        sed 's/^/     /' "$log" # pdftocairo and svgpost say little; all of it
        exit 1
      fi
      # tectonic's own error and warning lines, then TeX's error context.
      [[ -s $log ]] && grep -E '^(error|warning): ' "$log" |
        grep -v -e '/dev/null' -e 'something bad happened' -e 'unrecoverable error' -e 'you may need to' -e 'choose a different font' |
        sort -u | sed 's/^/     /'
      [[ -s $tmp/$name.log ]] && grep -A2 '^!' "$tmp/$name.log" | sed 's/^/     /'
    } >&2
    exit 1
  }
  (cd "$src" && tectonic -X compile -Z search-path="$src" --keep-logs --outdir "$tmp" "$tex") >"$log" 2>&1 ||
    fail "tectonic"
  # tectonic exits 0 when a glyph is missing from the font; a figure with a
  # hole in a label is broken all the same.
  if grep -q 'Missing character' "$tmp/$name.log"; then fail "missing character"; fi
  pdftocairo -svg "$tmp/$name.pdf" "$tmp/$name.raw.svg" 2>"$log" || fail "pdftocairo"
  size=$(python3 "$tools/svgpost.py" "$tmp/$name.raw.svg" "$tmp/$name.svg" 2>"$log") || fail "svgpost"
  [[ -s $log ]] && sed "s/^/     /" "$log" >&2
  mkdir -p "$out/pdf" "$out/svg"
  cp "$tmp/$name.pdf" "$out/pdf/.$name.pdf.tmp" && mv "$out/pdf/.$name.pdf.tmp" "$out/pdf/$name.pdf"
  cp "$tmp/$name.svg" "$out/svg/.$name.svg.tmp" && mv "$out/svg/.$name.svg.tmp" "$out/svg/$name.svg"
  printf 'ok   %-28s %s\n' "$name" "$size"
  exit 0
fi

out=$here gen=$here/gen check=0
if [[ ${1:-} == --check ]]; then
  [[ $# -eq 2 ]] || { echo "usage: $0 --check DIR" >&2; exit 2; }
  mkdir -p "$2"
  out=$(cd "$2" && pwd) gen=$out/gen check=1
  shift 2
fi
names=("$@")

status=0

# Generated sources first: data/NAME.toml -> gen/NAME.tex.
mkdir -p "$gen"
for toml in "$here"/data/*.toml; do
  [[ -e $toml ]] || continue
  name=$(basename "$toml" .toml)
  if ((${#names[@]})) && [[ " ${names[*]} " != *" $name "* ]]; then continue; fi
  if [[ -e $src/$name.tex ]]; then
    echo "FAIL $name: both src/$name.tex and data/$name.toml exist" >&2
    status=1
    continue
  fi
  kind=$(python3 -c '
import sys, tomllib
try:
    print(tomllib.load(open(sys.argv[1], "rb")).get("kind", ""))
except tomllib.TOMLDecodeError as e:
    sys.exit(e)' "$toml" 2>&1) ||
    { echo "FAIL $name: data/$name.toml: $kind" >&2; status=1; continue; }
  if [[ -z $kind || ! -f $tools/$kind.py ]]; then
    echo "FAIL $name: data/$name.toml: kind \"$kind\" has no generator tools/$kind.py" >&2
    status=1
    continue
  fi
  if ! python3 "$tools/$kind.py" "$toml" "$gen/$name.tex.tmp" --preamble "$src"; then
    echo "FAIL $name: generator tools/$kind.py" >&2
    rm -f "$gen/$name.tex.tmp"
    status=1
    continue
  fi
  mv "$gen/$name.tex.tmp" "$gen/$name.tex"
done

# The figures to build: every src/*.tex but the preamble, and every generated
# source whose data file still exists.
figs=()
for tex in "$src"/*.tex; do
  [[ -e $tex && $(basename "$tex") != preamble.tex ]] && figs+=("$tex")
done
for toml in "$here"/data/*.toml; do
  [[ -e $toml ]] || continue
  name=$(basename "$toml" .toml)
  [[ -e $gen/$name.tex && ! -e $src/$name.tex ]] && figs+=("$gen/$name.tex")
done

if ((${#names[@]})); then
  chosen=()
  for name in "${names[@]}"; do
    found=
    for tex in "${figs[@]}"; do
      [[ $(basename "$tex" .tex) == "$name" ]] && found=$tex
    done
    if [[ -n $found ]]; then chosen+=("$found"); else echo "FAIL $name: no src/$name.tex or data/$name.toml" >&2; status=1; fi
  done
  figs=(${chosen[@]+"${chosen[@]}"})
fi

jobs=${FIG_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)}
if ((${#figs[@]})); then
  printf '%s\n' "${figs[@]}" | LC_ALL=C sort | xargs -P "$jobs" -I{} "$here/build.sh" --one {} "$out" || status=1
fi

# A full build removes the outputs of figures whose source is gone.
if ((check == 0 && ${#names[@]} == 0)); then
  for f in "$out"/pdf/*.pdf "$out"/svg/*.svg; do
    [[ -e $f ]] || continue
    name=$(basename "${f%.*}")
    if [[ ! -e $src/$name.tex && ! -e $here/data/$name.toml ]]; then
      echo "removed ${f#"$here"/} (no source)"
      rm -f "$f"
    fi
  done
fi

if ((status)); then echo "figures: some figures failed" >&2; fi
exit $status
