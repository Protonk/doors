#!/bin/sh
# Run from a checkout with the pinned Lean and Julia dependencies available.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
python3 tools/claims.py audit
(
    cd lean
    # The default replay can load many copies of Mathlib simultaneously.
    lake env leanchecker Doors
)
python3 tools/cases.py
