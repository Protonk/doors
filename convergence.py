"""Validate, measure and draw three constructive approximations of the Mitchell error."""

import argparse
from fractions import Fraction
from math import cos, pi, sin, sqrt, tau
from pathlib import Path

from doors import place
from fit import cells, score
from search import chords, mitchell
from thickness import boundary_profile
from unroll import COLORS, INK, RED, text
from weave import at_length, weave, word


def check(rooms):
    doors = word(rooms)
    x0, y0 = rooms[0]
    actual = place(doors)
    if actual is None or any((x-x0, y-y0) != p for (x, y), p in zip(rooms, actual)):
        raise ValueError("invalid walk")
    return doors


def footprint(rooms):
    """Compress horizontal runs of adjacent squares into SVG rectangles."""
    rows = {}
    for x, y in rooms:
        rows.setdefault(y, []).append(x)
    for y, xs in rows.items():
        xs.sort()
        left = prev = xs[0]
        for x in xs[1:] + [xs[-1]+2]:
            if x != prev+1:
                length = prev+1-left
                yield f"M{left},{y-.5}h{length}v1h-{length}Z"
                left = x
            prev = x


def line(points, color, width):
    data = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    return f'<polyline points="{data}" fill="none" stroke="{color}" stroke-width="{width}"/>'


def panel(rooms, r2):
    n = len(rooms)
    doors = check(rooms)
    p = boundary_profile(rooms, (Fraction(-1, 2), 0), r2)
    rows = cells(p, 1024)
    share = n / (pi*r2)
    if abs(sum(c.mean for c in rows) / len(rows) - share) > 1e-9:
        raise ValueError("profile failed area check")
    rms = score(rows, chords(mitchell, len(rows))).rms
    print(f"{n:>9,} rooms   Share {share:.6f}   RMS {rms:.6f}")
    scale = 177 / sqrt(r2)
    purple = COLORS["occupied"]
    xs = [i/1024 for i in range(1025)]
    yield text(0, 132, f"{n:,} rooms", 22, weight=700)
    yield f'<circle cy="335" r="177" fill="#f4f3fa" stroke="{INK}"/>'
    yield (f'<path transform="translate(0 335) scale({scale} {-scale})" '
           f'fill="{purple}" d="{"".join(footprint(rooms))}"/>')
    yield line(((177*sqrt(mitchell(x))*cos(tau*x), 335-177*sqrt(mitchell(x))*sin(tau*x))
                for x in xs), RED, 1.8)
    yield f'<circle cy="335" r="3" fill="{INK}" stroke="white"/>'
    yield text(0, 550, f"RMS error   {rms:.5f}", 19, weight=700)
    for y in (580, 660, 740):
        yield f'<path d="M-177 {y}h354" stroke="#c7c5d1"/>'
    for i in range(5):
        x = -177 + 88.5*i
        yield f'<path d="M{x} 580v160" stroke="#e1dfeb"/>'
        yield text(x, 765, f"{i*90}°", 15)
    yield line(((-177+354*(i+.5)/1024, 740-160*c.mean) for i, c in enumerate(rows)), purple, 1.6)
    yield line(((-177+354*x, 740-160*mitchell(x)) for x in xs), RED, 2)
    # Keep the full witness recoverable without displaying a very long caption.
    yield f'<metadata>{doors}</metadata>'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rooms", nargs=3, type=int, help="three exact lengths (at least 1992 each)")
    args = parser.parse_args()
    if args.rooms and min(args.rooms) < 1992:
        parser.error("use lengths of at least 1992")
    cases = (at_length(n) for n in args.rooms) if args.rooms else (weave(b) for b in (7, 11, 21))
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1350" height="830" '
           'viewBox="0 0 1350 830" font-family="Helvetica, Arial, sans-serif">',
           '<rect width="100%" height="100%" fill="white"/>',
           text(675, 46, "Walking the Mitchell curve", 32, weight=700),
           text(655, 83, "Purple shows the rooms and their angular thickness.", 18, "end", COLORS["occupied"]),
           text(670, 83, "Red shows the target region’s boundary and its thickness.", 18, "start", RED)]
    for x, case in zip((235, 675, 1115), cases):
        out.append(f'<g transform="translate({x} 0)">')
        out.extend(panel(*case))
        out.append("</g>")
    for i in range(3):
        out.append(text(43, 585 + i*80, f"{1-i/2:g}", 15, "end"))
    out.append(text(675, 811, "One turn from due east   ·   Each plotted value averages one of 1,024 angular intervals.", 17))
    name = "run-fixed.svg" if args.rooms else "run-convergence.svg"
    Path(name).write_text("\n".join(out + ["</svg>", ""]), encoding="utf-8")
    print(name)


if __name__ == "__main__":
    main()
