"""Locate worst angular error against the continuous Mitchell arch."""

import argparse
from math import degrees, sqrt

from examples.convergence import footprint
from examples import output_path
from doors_core.weave import at_length, neighbor_plans, smallest_shift, weave
from doors_core.worst import measure
from examples.unroll import INK, RED, text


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


def compare_heights(lengths):
    """Measure all candidates so a smaller shift can be checked against actual error."""
    print("     rooms    b      shift t     due east       worst       angle    rule")
    for n in lengths:
        plans = list(neighbor_plans(n))
        selected = smallest_shift(plans)
        for plan in plans:
            east, peaks = measure(*plan.build())
            error, angle = max(peaks)
            labels = []
            if plan is plans[0]:
                labels.append("default")
            if plan is selected:
                labels.append("smallest |t|")
            rule = ", ".join(labels) or "candidate"
            print(f"{n:10,} {plan.b:4}   {plan.threshold:+10.6f}    {east:.6f}"
                  f"    {error:.6f}    {degrees(angle):7.3f}°    {rule}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rooms", type=int, nargs="+", help="compare at the same exact lengths")
    parser.add_argument("--neighbors", action="store_true",
                        help="print the uniform comparison at nearby heights for --rooms")
    args = parser.parse_args()
    if args.rooms and min(args.rooms) < 1992:
        parser.error("use lengths of at least 1992")
    if args.neighbors:
        if not args.rooms:
            parser.error("--neighbors needs at least one length in --rooms")
        compare_heights(args.rooms)
        return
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
        output = output_path(f"run-worst-{args.rooms[0]}.svg")
        output.write_text("\n".join(out + ["</svg>", ""]), encoding="utf-8")
        print(output)


if __name__ == "__main__":
    main()
