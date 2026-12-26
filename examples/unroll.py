"""Draw the run, its radial filling and the area-preserving strip as one SVG."""

import argparse
from math import atan2, ceil, cos, degrees, sin, sqrt, tau

from examples import output_path
from doors_core.strip import Strip
from doors_core.walk import corners, place, sample, squared_distance

INK = "#211d38"
RED = "#cc2248"
COLORS = {"occupied": "#70449b", "before": "#ffda87", "between": "#ef8358",
          "beyond": "#e9edf5"}
RADIUS = 180
LEFT, TOP, WIDTH, HEIGHT = 90, 685, 1080, 210


def angle(ray):
    return atan2(ray[1], ray[0]) % tau


def limits(sector):
    # The last sector ends at 2π, on the opposite edge from the first.
    return angle(sector.start), angle(sector.end) or tau


def highlight(sectors):
    """Prefer a sector with a large gap between rooms, then one with a central gap."""
    def score(sector):
        areas = sector.areas()
        return areas["between"], areas["before"], areas["occupied"]

    return max(sectors, key=score)


def polygon(points):
    return "M" + " ".join(f"{x:.2f},{y:.2f}" for x, y in points) + "Z"


def curve(wall, angles, r2):
    """Strip height is 1 - r²/R². SVG measures down from the top instead."""
    coord = sin if wall.axis else cos
    d = float(wall.offset)
    for t in angles:
        r = d / coord(t) if d else 0
        yield LEFT + WIDTH * t / tau, TOP + HEIGHT * r * r / float(r2)


def paths(strip):
    """Use the same wall segments in both views. Only the drawing samples curves."""
    disk, flat = [], []
    scale = RADIUS / sqrt(strip.r2)
    for sector in strip.sectors:
        lo, hi = limits(sector)
        steps = max(12, ceil(WIDTH * (hi - lo) / tau))
        angles = [lo + (hi - lo) * i / steps for i in range(steps + 1)]

        for kind, inner, outer in sector.pieces():
            points = [wall.point(ray) for wall, ray in
                      [(inner, sector.start), (outer, sector.start),
                       (outer, sector.end), (inner, sector.end)]]
            disk.append((kind, polygon((x * scale, -y * scale) for x, y in points)))
            band = [*curve(inner, angles, strip.r2), *curve(outer, reversed(angles), strip.r2)]
            flat.append((kind, polygon(band)))

    def paint(parts):
        # A compound path avoids hairline cracks between adjacent pieces.
        return "".join(f'<path fill="{color}" d="{data}"/>' for kind, color in COLORS.items()
                       if (data := "".join(p for k, p in parts if k == kind)))

    return paint(disk), paint(flat)


def text(x, y, label, size=17, anchor="middle", color=INK, weight=400):
    return (f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" '
            f'fill="{color}" font-weight="{weight}">{label}</text>')


def marker(x, y):
    return f'<circle cx="{x}" cy="{y}" r="5" fill="white" stroke="{INK}" stroke-width="2"/>'


def plan(rooms, strip):
    """Leave gaps for walls and bridge consecutive rooms, as in the original drawing."""
    cx, cy = strip.center
    step = RADIUS / sqrt(strip.r2)
    side = step - min(3, step * .10)
    points = [((x - cx) * step, (cy - y) * step) for x, y in rooms]
    path = " ".join(f"{x},{y}" for x, y in points)
    purple = COLORS["occupied"]
    shapes = [f'<polyline points="{path}" fill="none" stroke="{purple}" stroke-width="{step*.35}"/>']
    labels = []
    size = min(20, step * .42)
    for i, (x, y) in enumerate(points, 1):
        shapes.append(f'<rect x="{x-side/2}" y="{y-side/2}" width="{side}" '
                      f'height="{side}" fill="{purple}"/>')
        labels.append(text(x, y + size * .35, i, size, color="white", weight=700))
    return "".join(shapes), "".join(labels)


def svg(rooms, strip, caption):
    disk, flat = paths(strip)
    squares, numbers = plan(rooms, strip)
    sector = highlight(strip.sectors)
    ray = sum(limits(sector)) / 2
    ids = iter(b.room for b in sector.bands)
    hits = ", ".join(str(next(ids)) if kind == "occupied" else "gap"
                     for kind, _, _ in sector.pieces())
    cx, cy = strip.center
    contacts = [angle((x - cx, y - cy)) for x, y in corners(rooms)
                if squared_distance((x, y), strip.center) == strip.r2]
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1240" height="965" '
        'viewBox="0 0 1240 965" font-family="Helvetica, Arial, sans-serif">',
        f'<title>{caption}</title>',
        '<rect width="100%" height="100%" fill="white"/>',
        text(620, 46, f"Unrolling a {len(rooms)}-room run", 32, weight=700),
        text(620, 80, f"{caption}     ·     D = {2*sqrt(strip.r2):.4f}", 18),
        text(307, 128, "A    Rooms and passages", 23, weight=700),
        text(933, 128, "B    Radial filling", 23, weight=700),
    ]
    for mid, drawing in [(307, squares), (933, disk)]:
        out.extend([
            f'<g transform="translate({mid} 335)">',
            f'<circle r="{RADIUS}" fill="{COLORS["beyond"]}"/>', drawing,
            f'<circle r="{RADIUS}" fill="none" stroke="{INK}" stroke-width="2"/>',
            f'<path d="M0 0H{RADIUS}" stroke="{INK}" stroke-dasharray="4 4"/>',
            text(RADIUS + 25, 6, "0°"),
            f'<path d="M0 0L{RADIUS*cos(ray)} {-RADIUS*sin(ray)}" stroke="{RED}" stroke-width="2.5"/>',
            numbers if mid == 307 else f'<circle r="4" fill="{INK}" stroke="white"/>',
        ])
        out.extend(marker(RADIUS*cos(t), -RADIUS*sin(t)) for t in contacts)
        out.append("</g>")
    out.extend([
        text(307, 555, f"{len(contacts)} corners touch the rim"),
        text(933, 555, f"Extra area = {float(strip.added):.4f} square units"),
        '<path d="M65 579H1175" stroke="#d1cfdd"/>',
        text(LEFT, 615, "C    The disk cut at 0° and unrolled", 23, "start", weight=700),
        text(1170, 615, f"From the center at {degrees(ray):.1f}°  →  {hits}",
             17, "end", RED),
    ])
    legend = [("occupied", "Rooms", strip.occupied), ("before", "Before first hit", strip.before),
              ("between", "Between hits", strip.between),
              ("beyond", "Past last hit or no hit", strip.disk_area - strip.occupied - strip.added)]
    for i, (kind, name, area) in enumerate(legend):
        x = LEFT + i * WIDTH / 4
        out.append(f'<rect x="{x}" y="643" width="18" height="18" fill="{COLORS[kind]}"/>')
        out.append(text(x + 26, 658, f"{name}   {area / strip.disk_area:.3%}", 17, "start"))
    out.extend([
        f'<rect x="{LEFT}" y="{TOP}" width="{WIDTH}" height="{HEIGHT}" fill="{COLORS["beyond"]}"/>',
        flat, text(75, TOP + 6, "Center", 16, "end"), text(75, TOP + HEIGHT + 5, "Rim", 16, "end"),
        f'<path d="M{LEFT} {TOP}h{WIDTH}M{LEFT} {TOP+HEIGHT}h{WIDTH}" stroke="{INK}"/>',
    ])
    for j in range(9):
        x = LEFT + j * WIDTH / 8
        out.append(f'<path d="M{x} {TOP}v{HEIGHT}" stroke="#888398" stroke-dasharray="3 5"/>')
        out.append(text(x, TOP + HEIGHT + 26, f"{45*j}°", 16))
    out.append(f'<path d="M{LEFT+WIDTH*ray/tau} {TOP}v{HEIGHT}" stroke="{RED}" stroke-width="2.5"/>')
    for t in contacts:
        out.append(marker(LEFT + WIDTH*t/tau, TOP + HEIGHT))
        if t == 0:
            out.append(marker(LEFT + WIDTH, TOP + HEIGHT))
    out.append(text(630, 952, "Angle counterclockwise from the right   ·   0° and 360° meet", 16))
    return "\n".join(out + ["</svg>", ""])


def select_run(parser):
    parser.add_argument("n", type=int, nargs="?", help="room count (default 32)")
    parser.add_argument("--seed", type=int, help="random seed (default 42)")
    parser.add_argument("--doors", help="draw a specific valid door string")
    args = parser.parse_args()
    if args.doors is not None:
        if args.n is not None or args.seed is not None:
            parser.error("use --doors alone")
        doors = args.doors
        try:
            rooms = place(doors)
        except ValueError as exc:
            parser.error(str(exc))
        if rooms is None:
            parser.error("the run is blocked")
        caption = doors
        name = doors
    else:
        n = 32 if args.n is None else args.n
        seed = 42 if args.seed is None else args.seed
        if n < 1:
            parser.error("a run needs at least one room")
        doors, rooms = sample(n, seed)
        caption = f"Seed {seed}     ·     {doors}"
        name = f"{n}-{seed}"
    return args, rooms, caption, name


def main():
    _, rooms, caption, name = select_run(argparse.ArgumentParser(description=__doc__))
    strip = Strip(rooms)
    output = output_path(f"run-{name}-strip.svg")
    output.write_text(svg(rooms, strip, caption), encoding="utf-8")
    print(f"{caption}   D²={4*strip.r2}   Share={strip.occupied/strip.disk_area:.6f}")
    print(f"Added={float(strip.added):.6f}   Before={float(strip.before):.6f}   "
          f"Between={float(strip.between):.6f}   drawing={output}")


if __name__ == "__main__":
    main()
