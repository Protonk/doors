"""Exact Python model for comparing first-pass rim certificates.

This uses unbounded-exponent binary arithmetic with p significand bits and
directed rounding after each displayed operation. It is not a machine-format
emulator.
"""

from itertools import product

from doors_core.intervals import distance, outward
from doors_core.reversal import history, path
from doors_core.walk import corners, squared_distance


def detour_bounds(t, upper, p):
    room = (2*t, 2*int(upper))
    return tuple(distance(p, c, (t, 1))[1] for c in corners([room]))


def corner_retries(bounds, cutoff, closed=False):
    """Retries for strict U < cutoff, or closed U <= cutoff."""
    return tuple(u > cutoff if closed else u >= cutoff for u in bounds)


def detour_transcript(t, upper, extra=0, closed=False):
    m = t*t + t + 2
    p = m.bit_length() + extra
    return corner_retries(detour_bounds(t, upper, p), m+1, closed)


def exact_once_transcript(t, upper, closed=False):
    """Control for the p+1 detour test. Round only the exact distance."""
    m = t*t + t + 2
    p = m.bit_length() + 1
    room = (2*t, 2*int(upper))
    return corner_retries(once_bounds(room, (t, 1), p), m+1, closed)


def middle_expected(t, upper, extra=0):
    """Expected p/p+1/p+2 four-corner pattern from DIAGNOSTICS."""
    if extra == 0:
        return (False, False, bool(not upper), bool(upper))
    if extra == 1:
        visible = t not in (2, 5, 90)
        return (False, False, bool(not upper) and visible, bool(upper) and visible)
    if extra >= 2:
        return (False, False, False, False)
    raise ValueError("expected p or greater precision")


def once_bounds(room, center, p):
    for c in corners([room]):
        d = squared_distance(c, center)
        yield outward(p, d, d)[1]


def first_pass(room, center, m):
    """Apply all three tests to the same first upper bound.

    Keep the controls at exactly the same precision. Callers supply
    true enclosing disks so each second pass succeeds.
    """
    if m < 0 or m % 2:
        raise ValueError("expected nonnegative even m for a minimum disk")
    p = max(2, m.bit_length())
    u = max(distance(p, c, center)[1] for c in corners([room]))
    once = max(once_bounds(room, center, p))
    return dict(strict=u >= m+1, closed=u > m+1, wide=u > m+2,
                once_strict=once >= m+1, once_closed=once > m+1)


def flagship_transcript(u, bit):
    # Original entrance frame, one unit left of the translated drawing.
    return first_pass((2*u-1, 0 if bit else 2), (u-1, 3), u*u + u + 12)


def all_flags_for_history(rooms, disks):
    """One Boolean per arrival, including false for every public skip."""
    if len(rooms) != len(disks):
        raise ValueError("expected one disk per room")
    rows = {mode: [] for mode in ("strict", "closed", "wide", "once_strict", "once_closed")}
    for room, (center, r2) in zip(rooms, disks):
        eligible = all(c.denominator == 1 for c in center) and r2.denominator == 2
        flags = first_pass(room, center, int(r2)) if eligible else {}
        for mode, values in rows.items():
            values.append(flags.get(mode, False))
    return {mode: tuple(values) for mode, values in rows.items()}


def flagship_word(bits):
    """Construct the unpadded turn word from the recipe in RECOVERY.md."""
    approach = "LRRLRLRLRLRLRRLLRRLLRRLLRLRRL"
    bridge = "LRLRLRLRLRLRRL"
    turns = ["RRLRLRLLRL" + ("RLLR" if bit else "LRRL") for bit in bits]
    tail = "RLRRL" + "RRLL" * (4 * len(bits) + 2) + "RL"
    return approach + bridge.join(turns) + tail


if __name__ == "__main__":
    print("word    strict  closed    wide   once<  once<=   (distinct full histories)")
    for n in (1, 2, 3):
        seen = {}
        for bits in product((0, 1), repeat=n):
            rooms = path(flagship_word(bits))[1:-1]
            for mode, flags in all_flags_for_history(rooms, history(rooms)).items():
                seen.setdefault(mode, set()).add(flags)
        print(f"{n} bits", *(f"{len(rows):7}" for rows in seen.values()))
