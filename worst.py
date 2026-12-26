"""Locate worst angular error against the continuous Mitchell arch."""

import argparse
from fractions import Fraction
from math import atan, degrees, log, pi, sqrt, tau
from pathlib import Path

from convergence import check, footprint
from search import mitchell
from thickness import arcs, boundary_profile, value
from unroll import INK, RED, text
from weave import at_length, weave

PEAK = tau * (1/log(2) - 1)


def monotone(ab, lo, hi):
    """Cut where either the target or the thickness changes monotonicity."""
    a, b = ab
    cuts = [PEAK, pi/2, pi, 3*pi/2]
    if a and b and a*b > 0:
        # A sec² + B csc² is stationary when tan⁴ = B/A.
        t = atan(float(b/a)**.25)
        cuts.extend((t, pi-t, pi+t, tau-t))
    return [lo] + sorted(t for t in cuts if lo < t < hi) + [hi]


def peak_error(pieces, tolerance=1e-6):
    """Estimate the supremum over open sectors, including both one-sided limits.

    On monotone pieces, all values lie between the endpoints. Subdivide
    while pairing opposite endpoints could improve the best error by more
    than tolerance. Bounds use ordinary floating-point arithmetic.
    """
    if tolerance <= 0:
        raise ValueError("use a positive tolerance")
    best = (0., 0.)
    for lo, hi, ab in pieces:
        cuts = monotone(ab, lo, hi)
        samples = [(t, value(ab, t), mitchell(t/tau)) for t in cuts]
        stack = list(zip(samples, samples[1:]))
        while stack:
            left, right = stack.pop()
            u, f, g = left
            v, h, k = right
            best = max(best, (abs(f-g), u), (abs(h-k), v))
            if max(abs(f-k), abs(h-g)) > best[0] + tolerance:
                t = (u+v)/2
                if u < t < v:
                    mid = (t, value(ab, t), mitchell(t/tau))
                    stack.extend(((left, mid), (mid, right)))
    return best


def axis_error(rooms, r2):
    """Closed squares can contribute from either side of the vertical diameter."""
    # Centers are (x+1/2, y). No horizontal wall goes through the origin.
    seen = {y for x, y in rooms if x in (-1, 0)}
    for sign, t in [(1, pi/2), (-1, 3*pi/2)]:
        # The row at zero extends half a unit along either ray.
        mass = .25 if 0 in seen else 0.
        mass += sum(2*abs(y) for y in seen if sign*y > 0)
        yield abs(mass/float(r2) - mitchell(t/tau)), t


def measure(rooms, r2):
    """Return due-east thickness and the largest error in each degree."""
    check(rooms)
    p = boundary_profile(rooms, (Fraction(-1, 2), 0), r2)
    bins = [[] for _ in range(360)]
    for lo, hi, ab in arcs(p):
        for i in range(max(0, int(degrees(lo))-1), min(360, int(degrees(hi))+2)):
            a, b = max(lo, tau*i/360), min(hi, tau*(i+1)/360)
            if a < b:
                bins[i].append((a, b, ab))
    peaks = [peak_error(pieces) for pieces in bins]
    for error, angle in axis_error(rooms, r2):
        i = round(degrees(angle))
        peaks[i] = max(peaks[i], (error, angle))
    return value(p[0][1], 0), peaks


def panel(rooms, r2, peaks, uniform):
    color = "#076e73" if uniform else "#71459b"
    label = "Moved join, rim inward" if uniform else "Original, center outward"
    error, angle = max(peaks)
    scale = 137 / sqrt(r2)
    yield f'<g transform="translate(0 {500 if uniform else 165})">'
    yield text(390, 0, label, 21, "start", color, 700)
    yield text(1110, 0, f"Worst error   {error:.4f}   at   {degrees(angle):.3f}°", 18, "end", RED, 700)
    yield f'<circle cx="185" cy="112" r="137" fill="#f5f6fa" stroke="{INK}"/>'
    yield (f'<path transform="translate(185 112) scale({scale} {-scale})" '
           f'fill="{color}" d="{"".join(footprint(rooms))}"/>')
    yield (f'<path transform="translate(185 112) rotate({-degrees(angle)})" '
           f'd="M0 0H137" stroke="{RED}" stroke-width="2.5"/>')
    yield f'<circle cx="185" cy="112" r="4" fill="{INK}" stroke="white"/>'
    for j in range(5):
        y = 243-50*j
        yield f'<path d="M390 {y}h720" stroke="#dedde6"/>'
        yield text(378, y+5, f"{j/4:g}", 14, "end")
        yield text(390+180*j, 269, f"{j*90}°", 15)
    for i, (v, _) in enumerate(peaks):
        fill = RED if v == error else color
        yield f'<rect x="{390+2*i}" y="{243-200*v}" width="2" height="{200*v}" fill="{fill}"/>'
    yield "</g>"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rooms", type=int, nargs="+", help="compare at the same exact lengths")
    args = parser.parse_args()
    if args.rooms and min(args.rooms) < 1992:
        parser.error("use lengths of at least 1992")
    print("   b    routing      rooms    due east       worst       angle")
    draw = args.rooms and len(args.rooms) == 1
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1180" height="820" '
           'viewBox="0 0 1180 820" font-family="Helvetica, Arial, sans-serif">',
           '<rect width="100%" height="100%" fill="white"/>']
    if draw:
        out += [text(590, 50, f"Worst angular error at {args.rooms[0]:,} rooms", 31, weight=700),
                text(590, 86, "Each bar shows the largest absolute error in one degree. Red marks the worst direction.", 18)]
    for size in args.rooms or [7, 11, 15, 21]:
        for uniform in (False, True):
            build = at_length if args.rooms else weave
            rooms, r2 = build(size, uniform=uniform)
            east, peaks = measure(rooms, r2)
            worst, angle = max(peaks)
            if draw:
                out.extend(panel(rooms, r2, peaks, uniform))
            name = "uniform" if uniform else "original"
            b = "-" if args.rooms else str(size)
            print(f"{b:>4}   {name:>8} {len(rooms):10,}    {east:.6f}    {worst:.6f}    {degrees(angle):7.3f}°")

    if draw:
        output = Path(f"run-worst-{args.rooms[0]}.svg")
        output.write_text("\n".join(out + ["</svg>", ""]), encoding="utf-8")
        print(output)


if __name__ == "__main__":
    main()
