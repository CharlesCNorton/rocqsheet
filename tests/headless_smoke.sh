#!/usr/bin/env bash
# Copyright (c) 2026 CharlesCNorton.  Licensed under the MIT License.
#
# Headless smoke for the rocqsheet binary.  Loads a fixture save
# file and asserts that --eval against a list of known cells returns
# the expected values and that --print-csv prints a known row.  Exits
# non-zero on any mismatch so CI fails loudly.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
BIN="$REPO_ROOT/_build/cmake/rocqsheet"
FIX="$SCRIPT_DIR/fixtures/headless_smoke.txt"

if [ ! -x "$BIN" ]; then
  echo "headless_smoke: binary not found at $BIN; run 'make build' first" >&2
  exit 1
fi
if [ ! -f "$FIX" ]; then
  echo "headless_smoke: fixture not found at $FIX" >&2
  exit 1
fi

fails=0
ok=0

# assert_eval <CellRef> <expected stdout>
assert_eval() {
  local ref="$1" want="$2"
  local got
  got="$("$BIN" --headless --load "$FIX" --eval "$ref")"
  if [ "$got" = "$want" ]; then
    ok=$((ok + 1))
  else
    echo "FAIL --eval $ref: got [$got] want [$want]" >&2
    fails=$((fails + 1))
  fi
}

# Sheet 2 is the active sheet on load (last S= directive wins).
# Refs sheet: A1=100, B1=A1, C1=B1, D1=C1.
assert_eval A1 100
assert_eval B1 100
assert_eval C1 100
assert_eval D1 100
# Empty cell on the active sheet renders as 0.
assert_eval Z99 0

# Typed literals (row 10 of the Refs sheet) + negative-power float.
assert_eval A10 TRUE
assert_eval B10 FALSE
assert_eval C10 3.14
assert_eval D10 -2.5
assert_eval E10 hello
assert_eval F10 0.125

# COUNT (numeric), COUNTA (non-empty), RANGE_SIZE (cardinality).
assert_eval A11 4
assert_eval B11 4
assert_eval C11 6

# IF-aggregates over the Refs row (A1..D1 all evaluate to 100).
assert_eval D11 4
assert_eval E11 400
assert_eval F11 100

# variance over four identical values is 0.
assert_eval A12 0
assert_eval B12 0

# string operators.
assert_eval A13 HI
assert_eval B13 ho

# order statistics and NPV (A1..D1 all evaluate to 100).
assert_eval C13 100
assert_eval D13 400

# lookups (A1..D1 all evaluate to 100).
assert_eval E13 100
assert_eval F13 1

# a YYYY-MM-DD literal commits as a date cell (epoch
# days); dates are integers to the evaluator.
assert_eval A14 20608
assert_eval B14 20609

# approximate-match lookup over the sorted key column, and DATEDIF
# whole years across the formula pipeline.
assert_eval D16 222
assert_eval E16 2
assert_eval F16 26

# explicit coercions; the fixture's R=/W=/Z= directives also ride
# through this load.
assert_eval A19 42
assert_eval B19 7
assert_eval C19 FALSE
assert_eval D19 1
assert_eval E19 6

# Row 21: AVG floors, IFERROR(COUNT(..)) is COUNT's value, an error
# under IFERROR reaches the fallback, ^ saturates at INT64_MAX, an
# inverted SUM is 0, an integer and a float add as floats, IF on 0.0
# takes the else branch, and NOT(TRUE) is 0.
assert_eval C21 -4
assert_eval D21 4
assert_eval E21 99
assert_eval F21 9223372036854775807
assert_eval G21 0
assert_eval H21 2.5
assert_eval I21 2
assert_eval J21 0

# --print-csv prints the same values, formulas evaluated.
mapfile -t csv_lines < <("$BIN" --headless --load "$FIX" --print-csv)
csv_row="${csv_lines[20]:-}"
want_row="-7,0,-4,4,99,9223372036854775807,0,2.5,2,0"
if [ "$csv_row" = "$want_row" ]; then
  ok=$((ok + 1))
else
  echo "FAIL --print-csv row 21: got [$csv_row] want [$want_row]" >&2
  fails=$((fails + 1))
fi

# --exec on a non-existent macro must report the pending engine and exit 3.
set +e
"$BIN" --headless --load "$FIX" --exec foo >/dev/null 2>&1
exec_rc=$?
set -e
if [ "$exec_rc" -eq 3 ]; then
  ok=$((ok + 1))
else
  echo "FAIL --exec: expected exit 3, got $exec_rc" >&2
  fails=$((fails + 1))
fi

echo "headless_smoke: $ok passed, $fails failed"
[ "$fails" -eq 0 ]
