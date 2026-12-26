#!/usr/bin/env python3
"""Recreate the shared examples with Python, then check them in Lean and Julia.

A point is a pair of integers. Each disk is {x, y, r2, support}, where each
number is [numerator, denominator] and support corners have doubled coordinates.
The attempt tree is visit / corner / attempt / [bits, lower × 4, upper × 4].
A skipped visit has no corners. A final comparison must certify Less.
"""

import argparse
from fractions import Fraction as F
from itertools import accumulate, product
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "lean-cases.json"
sys.path.insert(0, str(ROOT))
from doors_core.cantor import message
from doors_core.reversal import history, path, supports
from doors_core.walk import corners, place


def pair(q):
    return q.numerator, q.denominator


def reports(rooms, disks):
    rows = []
    for k, ((x, y), r2) in enumerate(disks, 1):
        witness = next(supports(rooms[:k], ((x, y), r2)))
        rows.append(dict(x=pair(x), y=pair(y), r2=pair(r2),
                         support=[(int(2*u), int(2*v)) for u, v in witness.corners]))
    return rows


def outward(p, lo, hi):
    """Exact rational endpoints, rounded independently, no exponent cutoff."""
    def floor(q):
        if not q:
            return F(0)
        e = abs(q.numerator).bit_length() - q.denominator.bit_length()
        if abs(q) < F(2)**e:
            e -= 1
        step = F(2)**(e + 1 - p)
        return (q // step) * step
    return floor(lo), -floor(-hi)


def distance(p, corner, center):
    squares = []
    for x, c in zip(corner, center):
        a, b = outward(p, x, x)
        l, h = outward(p, c, c)
        dx = outward(p, a - h, b - l)
        products = [u*v for u, v in product(dx, repeat=2)]
        squares.append(outward(p, min(products), max(products)))
    return outward(p, *(sum(v) for v in zip(*squares)))


def check_room(room, disk, extra=0):
    center, r2 = disk
    if any(x.denominator != 1 for x in center) or r2.denominator != 2:
        return []
    m = int(r2)
    bits = max(2, max(1, m.bit_length()) + extra)
    attempts = []
    for corner in corners([room]):
        steps = []
        for p in [bits, 2*bits]:
            lo, hi = distance(p, corner, center)
            if (4*lo).denominator != 1 or (4*hi).denominator != 1 or lo >= m+1:
                raise ValueError((p, lo, hi, m))
            steps.append([p, int(4*lo), int(4*hi)])
            if hi < m+1:
                break
        else:
            raise ValueError("uncertified corner")
        attempts.append(steps)
    return attempts


def retried(steps):
    return any(len(corner) > 1 for corner in steps)


def case(word, family="ordinary", bits=()):
    rooms = place(word) or []
    forward = history(rooms)
    omitted = history(rooms[1:]) if family == "cantor" else []
    attempts = [check_room(p, d) for p, d in zip(rooms, forward)]
    flags = list(map(retried, attempts))
    wide = [retried(check_room(p, d, 2)) for p, d in zip(rooms, forward)]
    if family == "cantor":
        decoded = [d[0][1] > F(5, 4) for d in omitted[11::4][:len(bits)]]
    elif family == "flag":
        decoded = flags[41::28][:(len(flags)-30)//44]
    else:
        decoded = []
    if decoded != list(bits):
        raise ValueError("decoder mismatch")
    return dict(word=word, family=family, points=path(word) if rooms else [],
                forward=reports(rooms, forward), backward=reports(rooms[::-1], history(rooms[::-1])),
                omitted=reports(rooms[1:], omitted), attempts=attempts, flags=flags,
                sticky=list(accumulate(flags, lambda x, y: x or y)), wide=wide, decoded=decoded)


def examples():
    for word in ["LLL", "L", "LLR", "LRR", "RLRLRLLRLLRLL", "RLRLRLLRLLRRL"]:
        yield case(word)
    for b in [False, True]:
        yield case(message([b]), "cantor", [b])
    # Read the two one-bit words and compare every emitted flag with the artwork.
    for panel in ElementTree.parse(ROOT / "docs/figures/recovery.svg").findall(".//*[@data-word]"):
        flags = panel.get("data-flags")
        entry = case(panel.get("data-word"), "flag", [flags[41] == "1"])
        if entry["flags"] != [c == "1" for c in flags]:
            raise ValueError("illustrated transcript changed")
        yield entry
    block = ["RRLRLRLLRLLRRL", "RRLRLRLLRLRLLR"]
    for bits in [[True, False], [False, True]]:
        body = "LRLRLRLRLRLRRL".join(block[b] for b in bits)
        yield case("LRRLRLRLRLRLRRLLRRLLRRLLRLRRL" + body +
                   "RLRRL" + "RRLL"*10 + "RL", "flag", bits)


def check_pairs(rows):
    for size in (26, 74, 118):
        a, b = (row for row in rows if len(row["word"]) == size)
        # Supports can differ between equal disks.
        for direction in ("forward", "backward"):
            for x, y in zip(a[direction], b[direction]):
                if any(x[k] != y[k] for k in ("x", "y", "r2")):
                    raise ValueError("disk histories differ")
        if size == 26:
            if a["omitted"][11]["y"] == b["omitted"][11]["y"]:
                raise ValueError("the omission did not distinguish detours")
        else:
            if (a["sticky"] != b["sticky"] or a["sticky"].index(True) != 5
                    or any(a["wide"] + b["wide"])):
                raise ValueError("sticky or high-precision control changed")
            delta = [i for i, (x, y) in enumerate(zip(a["flags"], b["flags"]), 1) if x != y]
            if delta != [42 + 28*j for j in range((size-30)//44)]:
                raise ValueError("unexpected flag difference")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh tests/lean-cases.json")
    parser.add_argument("--python-only", action="store_true", help="no Lean or Julia required")
    args = parser.parse_args()
    rows = list(examples())
    check_pairs(rows)
    encoded = "[\n" + ",\n".join(json.dumps(r, separators=(",", ":")) for r in rows) + "\n]\n"
    if args.write:
        FIXTURE.write_text(encoded, encoding="utf-8")
    if FIXTURE.read_text(encoding="utf-8") != encoded:
        raise SystemExit("Python output differs from tests/lean-cases.json")
    print(f"Python reproduced {len(rows)} examples", flush=True)
    if args.python_only:
        return
    subprocess.run(["lake", "build", "Doors.Examples.Cases"], cwd=ROOT / "lean", check=True)
    subprocess.run(["lake", "env", "lean", "--run", "Doors/Examples/Cases.lean", str(FIXTURE)],
                   cwd=ROOT / "lean", check=True)
    julia = os.getenv("JULIA") or shutil.which("julia") or Path.home() / ".juliaup/bin/julia"
    subprocess.run([julia, "--project=julia", "--startup-file=no", "--threads=1",
                    "julia/lean_cases.jl"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
