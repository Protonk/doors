"""Self-avoiding runs through rooms with left and right doors."""

import argparse
from fractions import Fraction
from itertools import product
from math import pi, sqrt
from pathlib import Path
from random import Random


def place(doors):
    """Return room centers in visit order, or None for a blocked run."""
    if not doors or set(doors) - {"L", "R"}:
        raise ValueError("expected a nonempty sequence of L and R")

    x, y = 0, 0
    dx, dy = 0, 1
    occupied = {(0, -1)}  # Reserve the entrance even when checking the exit.
    rooms = []
    for door in doors:
        rooms.append((x, y))
        occupied.add((x, y))
        dx, dy = (-dy, dx) if door == "L" else (dy, -dx)
        x, y = x + dx, y + dy
        if (x, y) in occupied:
            return None
    return rooms


def sample(n, seed):
    """Draw complete, equally likely door strings until one is valid."""
    if n < 1:
        raise ValueError("a run needs at least one room")
    rng = Random(seed)
    while True:
        doors = "".join(rng.choices("LR", k=n))
        rooms = place(doors)
        if rooms is not None:
            return doors, rooms


def valid_runs(n):
    """Exhaust all 2**n door strings for small n, including both exits."""
    for choices in product("LR", repeat=n):
        doors = "".join(choices)
        rooms = place(doors)
        if rooms is not None:
            yield doors, rooms


def circumcenter(a, b, c):
    """Center of the circle through three noncollinear points."""
    bx, by = b[0] - a[0], b[1] - a[1]
    cx, cy = c[0] - a[0], c[1] - a[1]
    b2, c2 = bx * bx + by * by, cx * cx + cy * cy
    scale = 2 * (bx * cy - by * cx)
    return (
        a[0] + (b2 * cy - c2 * by) / scale,
        a[1] + (c2 * bx - b2 * cx) / scale,
    )


def corners(rooms):
    offsets = list(product((Fraction(-1, 2), Fraction(1, 2)), repeat=2))
    return list(dict.fromkeys((x + dx, y + dy) for x, y in rooms for dx, dy in offsets))


def squared_distance(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def enclosing_circle(rooms):
    """Exact center and squared radius of the smallest disk containing all corners."""
    points = corners(rooms)
    center, r2 = points[0], 0
    # Each outside point must lie on the new boundary. Recheck earlier
    # points with that point fixed, until up to three points fix the circle.
    for i, a in enumerate(points):
        if squared_distance(center, a) <= r2:
            continue
        center, r2 = a, 0
        for j, b in enumerate(points[:i]):
            if squared_distance(center, b) <= r2:
                continue
            center = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
            r2 = squared_distance(center, a)
            for c in points[:j]:
                if squared_distance(center, c) > r2:
                    center = circumcenter(a, b, c)
                    r2 = squared_distance(center, a)
    return center, r2


def diameter(rooms):
    _, r2 = enclosing_circle(rooms)
    return 2 * sqrt(r2)


def measure(rooms):
    """Return D and the fraction of the enclosing disk covered by rooms."""
    d = diameter(rooms)
    return d, len(rooms) / (pi * (d / 2) ** 2)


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
    output = Path(f"run-{args.n}-{args.seed}.svg")
    output.write_text(svg(rooms, doors, args.seed), encoding="utf-8")
    print(f"n={args.n}  seed={args.seed}  doors={doors}")
    print(f"D={d:.6f}  Share={share:.6f}  drawing={output}")


if __name__ == "__main__":
    main()
