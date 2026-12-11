#!/usr/bin/env bash
# What to reread before working on a unit: the figures planned for it in
# book/units.toml and what the other units already say about it. When the
# folder named by BIB holds the outline of the book (see scripts/book.py), the
# unit's entry in the outline comes first.
#
#   ./scripts/unit.sh 0.5
set -euo pipefail
cd "$(dirname "$0")/.."
[ $# -eq 1 ] || { echo "usage: scripts/unit.sh UNIT" >&2; exit 2; }
exec python3 scripts/book.py brief "$1"
