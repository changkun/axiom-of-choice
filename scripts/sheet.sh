#!/usr/bin/env bash
# Contact sheets of the figures of a unit, six a sheet, as PNG under
# .cache/sheets, to look at.
#
#   ./scripts/sheet.sh 0.5
set -euo pipefail
cd "$(dirname "$0")/.."
[ $# -eq 1 ] || { echo "usage: scripts/sheet.sh UNIT" >&2; exit 2; }
exec python3 scripts/book.py sheet "$1"
