"""Compare the general weave and the paired-row walk for a solid disk."""

import argparse
from math import pi, sqrt

from examples.convergence import footprint
from examples import output_path
from doors_core.solid import MIN_ROOMS, inner_radius2, solid_plan
from doors_core.walk import enclosing_circle, valid_runs
from doors_core.weave import check, counts, layout, weave
from examples.unroll import COLORS, INK, text


def survey():
    r2, word = min((enclosing_circle(rooms)[1], w) for w, rooms in valid_runs(12))
    print(f"Best Share at 12 rooms   {word}   R² = {r2}   {12/(pi*r2):.6f}")
    print("  b       rooms     slab Share    b × deficit    paired Share")
    for b in range(7, 62, 2):
        r2, rows = layout(b)
        n = counts(b, rows, uniform=True)[1]
        share = n/(pi*r2)
        paired = solid_plan(n)
        print(f"{b:3} {n:11,} {share:14.6f} {b*(1-share):14.6f} {n/(pi*paired.r2):15.6f}")


def report(n):
    rooms, r2 = solid_plan(n).build()
    word = check(rooms)
    error = 1 - inner_radius2(rooms)/r2
    print(f"{len(word):,} rooms   R² = {r2}   Share {n/(pi*r2):.6f}"
          f"   worst deficit ≤ {error} (about {float(error):.6f})")


def comparison():
    """Use the same room scale for the two verified 37,920-room witnesses."""
    old = weave(11, lambda _: 1, uniform=True)
    n = len(old[0])
    new = solid_plan(n).build()
    scale = 219/sqrt(old[1])
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="675" '
           'viewBox="0 0 1080 675" font-family="Helvetica, Arial, sans-serif">',
           '<title>Two ways to fill a disk at the same room count and scale</title>',
           '<rect width="100%" height="100%" fill="white"/>',
           text(540, 41, f"Filling a disk with {n:,} rooms", 29, weight=700),
           text(540, 73, "Same room scale on both sides. Gold shows unoccupied area inside each disk.", 17)]
    for x, label, (rooms, r2) in [(270, "Uniform weave, b = 11", old),
                                  (810, "Paired rows", new)]:
        check(rooms)
        radius = scale*sqrt(r2)
        out.extend([text(x, 122, label, 21, weight=700),
                    f'<g transform="translate({x} 367)">',
                    f'<circle r="{radius}" fill="{COLORS["before"]}"/>',
                    f'<path transform="scale({scale} {-scale})" fill="{COLORS["occupied"]}" '
                    f'd="{"".join(footprint(rooms))}"/>',
                    f'<circle r="{radius}" fill="none" stroke="{INK}" stroke-width="1.5"/>',
                    '</g>', text(x, 624, f"Share {n/(pi*r2):.6f}", 22, weight=700),
                    text(x, 653, f"Squared diameter {int(4*r2):,}", 16)])
    return "\n".join(out+["</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rooms", nargs="+", type=int, help="check specified lengths instead of the survey")
    args = parser.parse_args()
    if args.rooms:
        if min(args.rooms) < MIN_ROOMS:
            parser.error(f"use lengths of at least {MIN_ROOMS}")
        for n in args.rooms:
            report(n)
    else:
        survey()
        output = output_path("run-solid.svg")
        output.write_text(comparison(), encoding="utf-8")
        print(output)


if __name__ == "__main__":
    main()
