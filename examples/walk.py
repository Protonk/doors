"""Self-avoiding runs through rooms with left and right doors."""

import argparse

from examples import output_path
from doors_core.walk import measure, sample


def svg(rooms, doors, seed):
    """Leave a white gap between squares and bridge only the doors taken."""
    xs, ys = zip(*rooms)
    left, top = min(xs), max(ys)
    step = 44
    width = step * (max(xs) - left + 2)
    height = step * (top - min(ys) + 2)
    points = [(step * (x - left + 1), step * (top - y + 1)) for x, y in rooms]
    path = " ".join(f"{x},{y}" for x, y in points)
    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}">',
        f'<title>{len(rooms)} rooms, seed {seed}, {doors}</title>',
        '<rect width="100%" height="100%" fill="white"/>',
        f'<polyline points="{path}" fill="none" stroke="black" stroke-width="16"/>',
    ]
    for i, (x, y) in enumerate(points, 1):
        lines.append(f'<rect x="{x-18}" y="{y-18}" width="36" height="36" fill="black"/>')
        if i == 1 or i == len(rooms):
            lines.append(f'<text x="{x}" y="{y+6}" fill="white" text-anchor="middle" '
                         f'font-family="sans-serif" font-size="17" font-weight="bold">{i}</text>')
    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=32, help="room count (default 32)")
    parser.add_argument("--seed", type=int, default=42, help="random seed (default 42)")
    args = parser.parse_args()
    if args.n < 1:
        parser.error("a run needs at least one room")
    doors, rooms = sample(args.n, args.seed)
    d, share = measure(rooms)
    output = output_path(f"run-{args.n}-{args.seed}.svg")
    output.write_text(svg(rooms, doors, args.seed), encoding="utf-8")
    print(f"n={args.n}  seed={args.seed}  doors={doors}")
    print(f"D={d:.6f}  Share={share:.6f}  drawing={output}")


if __name__ == "__main__":
    main()
