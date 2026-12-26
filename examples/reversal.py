"""Compare decisions and exact prefix circles in the two directions of a walk."""

import argparse
from math import dist, sqrt

from examples import output_path
from doors_core.reversal import (census, contacts, decisions, history, knowledge,
                                 matching_walks, path, reverse, summarize, supports)
from examples.unroll import COLORS, INK, RED, text

EXAMPLES = ("LLR", "LRLLRRL", "LLRLLRLLRLR", "RRLRRLRRLRLRRLRLR")


def survey(limit):
    """Use reversal to pair the two readings. Scalar metrics ignore the frame."""
    fields = {
        "C": lambda r: r.turns.count("compulsion"),
        "moves": lambda r: len(r.geometry.revisions),
        "first": lambda r: r.geometry.first_center,
        "set": lambda r: r.geometry.established,
        "travel": lambda r: r.geometry.travel,
        "cert": lambda r: r.certified,
    }
    print("Largest directional gaps. Lag is the largest certification delay in one direction.")
    print(" n   valid   C moves first set  travel cert lag  returns   equal decisions / unequal revisions")
    cache = {}
    records = {}
    for n in range(1, limit+1):
        runs = census(n, cache)
        pairs = [(w, r, runs[reverse(w)]) for w, r in runs.items()]
        gaps = {}
        for name, value in fields.items():
            # Both orientations occur. Round distances only to break numerical ties.
            gap, word = max(((round(value(a)-value(b), 10), w) for w, a, b in pairs),
                            key=lambda pair: pair[0])
            gaps[name] = gap
            if name not in records or gap > records[name][0]:
                records[name] = gap, word
        lag = max(r.certified - r.geometry.established for r in runs.values())
        returns = sum(r.geometry.last_departure is not None for r in runs.values())
        equal = [(a, b) for _, a, b in pairs if a.turns == b.turns]
        different = sum(a.geometry.revisions != b.geometry.revisions for a, b in equal)
        print(f"{n:2} {len(runs):7} {gaps['C']:3} {gaps['moves']:5} {gaps['first']:5}"
              f" {gaps['set']:3} {gaps['travel']:7.4f} {gaps['cert']:4} {lag:3}"
              f" {returns:8} {len(equal):13} / {different}")
    print("First witnesses attaining the largest gaps across these lengths")
    for name, (gap, word) in records.items():
        print(f"{name:>7}  {gap:10g}   {word}")


def point_label(p):
    return f"({p[0]}, {p[1]})"


def describe(word, full):
    points = path(word)
    forward = history(points[1:-1])
    backward = history(points[-2:0:-1])
    print(f"\n{word}   reverse {reverse(word)}   {len(word)} rooms")
    print("Active contacts (entrance 0, exit n+1)",
          [(i, j) for i, j, active in contacts(points) if active])
    print("Final center", point_label(forward[-1][0]), "  R²", forward[-1][1])
    print("Supporting room sets in forward numbering",
          sorted({s.rooms for s in supports(points[1:-1], forward[-1])}))
    for label, p, disks in (("Forward", points, forward), ("Reverse", points[::-1], backward)):
        turns = decisions(p)
        s = summarize(disks)
        pred = knowledge(p, disks)
        unknown = knowledge(p, disks, known_length=False)
        print(label, " ", "".join("!" if t == "compulsion" else "." for t in turns),
              "  compulsions", turns.count("compulsion"))
        print("  Revisions", s.revisions, f"  travel {s.travel:.6f}")
        print("  First final center", s.first_center, "  last departure", s.last_departure,
              "  permanent disk", s.established)
        print("  Known length predicts", pred, "  certifies", max(s.established, pred),
              "  unknown length certifies", unknown)
        if full:
            print("   k    room         turn          center               R²")
            for k, (room, turn, (center, r2)) in enumerate(zip(p[1:-1], turns, disks), 1):
                print(f"{k:4}    {point_label(room):13}{turn:14}{point_label(center):21}{r2}")
    return points, forward, backward


PURPLE = COLORS["occupied"]
GOLD = "#ffca62"
TEAL = "#00766d"
MUTED = "#586478"
GRID = "#d8dfe7"


def dot(x, y, r, fill, stroke="none", width=1):
    return (f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r:.2f}" fill="{fill}" '
            f'stroke="{stroke}" stroke-width="{width}"/>')


def line(points, color, width, dash="none"):
    coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
    return (f'<polyline points="{coords}" fill="none" stroke="{color}" stroke-width="{width}" '
            f'stroke-linejoin="round" stroke-linecap="round" stroke-dasharray="{dash}"/>')


def map_panel(points, turns, disks):
    center, r2 = disks[-1]
    # Include both gates in the framing even if they lie outside the disk.
    extent = max(sqrt(r2), *(abs(p[i]-center[i])+.45 for p in (points[0], points[-1])
                             for i in (0, 1)))
    scale = 164 / extent

    def xy(p):
        return 270 + scale*(p[0]-center[0]), 315 - scale*(p[1]-center[1])

    rooms = [xy(p) for p in points[1:-1]]
    centers = [xy(c) for c, _ in disks]
    trail = centers + [((a+c)/2, (b+d)/2) for (a,b), (c,d) in zip(centers, centers[1:])]

    def label_position(x, y):
        # Keep labels away from the path, including on a gate inside the disk.
        options = [(x+u*scale, y+v*scale) for v in (-.23, .23) for u in (-.23, .23)]
        def clearance(p):
            return min(dist(p, q) for q in trail)
        return options[0] if clearance(options[0]) > .21*scale else max(options, key=clearance)

    yield dot(270, 315, scale*sqrt(r2), "#f3f5f9", GRID, 1.5)
    yield line(rooms, PURPLE, scale*.32)
    for gate, room, name in [(points[0], rooms[0], "IN"), (points[-1], rooms[-1], "OUT")]:
        x, y = xy(gate)
        yield line([(x, y), room], MUTED, 1.5, "3 4")
        crowded = any(dist((x, y), q) < .46*scale for q in trail)
        if crowded:
            x, y = label_position(x, y)
        yield dot(x, y, min(19, scale*(.23 if crowded else .42)), "white", MUTED)
        size = min(11, scale*(.17 if crowded else .29))
        yield text(x, y+.35*size, name, size, color=INK, weight=700)
    side = scale*.94
    for k, ((x, y), turn) in enumerate(zip(rooms, turns), 1):
        forced = turn == "compulsion"
        fill = GOLD if forced else PURPLE
        yield (f'<rect x="{x-side/2:.2f}" y="{y-side/2:.2f}" width="{side:.2f}" height="{side:.2f}" '
               f'rx="{min(5,side*.08):.2f}" fill="{fill}"><title>Room {k} · {turn}</title></rect>')
        size = min(17, scale*.24, scale*.44/len(str(k)))
        u, v = label_position(x, y)
        yield text(u, v+.34*size, k, size, color=INK if forced else "white", weight=700)
    yield line(centers, "white", 7)
    yield line(centers, TEAL, 3.5)
    for k, ((x, y), disk) in enumerate(zip(centers, disks)):
        if not k or disk != disks[k-1]:
            yield dot(x, y, 4, TEAL, "white", 1.5)
    yield dot(270, 315, 7, "white", TEAL, 3)
    yield dot(270, 315, 2.5, TEAL)
    evidence = min(supports(points[1:-1], disks[-1]), key=lambda s: (max(s.rooms), len(s.corners)))
    for corner in evidence.corners:
        yield dot(*xy(corner), 5, RED, "white", 1.5)


def timeline(turns, disks, s):
    n = len(turns)
    dx = 427/n
    xs = [97 + (k+.5)*dx for k in range(n)]
    yield text(82, 565, "Room", 14, "end", MUTED)
    yield text(82, 593, "Turn", 14, "end", MUTED)
    yield text(82, 643, "Radius²", 14, "end", MUTED)
    yield text(82, 694, "Center", 14, "end", MUTED)
    yield line([(97, 612), (524, 612)], GRID, 1.5, "3 4")
    yield line([(97, 664), (524, 664)], GRID, 1)
    final, r2 = disks[-1]
    dots = []
    curve = []
    for i, (x, turn, (c, r)) in enumerate(zip(xs, turns, disks)):
        tick = (i+1) % ((n+9)//10) == 0 and i+1 < n-n/25
        if n <= 21 or i == 0 or i == n-1 or tick:
            yield text(x, 565, i+1, 13, color=MUTED)
        yield dot(x, 588, min(7, dx*.37), GOLD if turn == "compulsion" else PURPLE)
        y = 664-52*float(r/r2)
        curve.extend([(x-dx/2, y), (x+dx/2, y)])
        if i and disks[i] != disks[i-1]:
            dots.append(dot(x, y, min(4.5, dx*.32), TEAL, "white"))
        yield dot(x, 689, min(5, dx*.33), TEAL if c == final else GRID)
    yield line(curve, TEAL, 2)
    yield from dots
    yield text(270, 735, f"Center first correct at {s.first_center}    ·    Disk permanent at {s.established}",
               16, weight=700)


def svg(word, points, forward, backward):
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="800" '
           'viewBox="0 0 1200 800" font-family="Helvetica, Arial, sans-serif">',
           f'<title>Reversing {word} in one physical frame</title>',
           '<rect width="1200" height="800" fill="white"/>',
           text(600, 41, f"One walk, two directions   ·   {len(word)} rooms", 29, weight=700),
           dot(230, 74, 7, PURPLE), text(246, 80, "Choice", 16, "start"),
           dot(340, 74, 7, GOLD), text(356, 80, "Compulsion", 16, "start"),
           line([(490, 74), (514, 74)], TEAL, 3), text(527, 80, "Center path", 16, "start"),
           dot(665, 74, 6, "white", TEAL, 3), text(681, 80, "Final center", 16, "start"),
           dot(819, 74, 6, RED), text(835, 80, "Supporting corners", 16, "start"),
           line([(600, 110), (600, 748)], GRID, 1)]
    for left, label, w, p, disks in [(30, "Forward", word, points, forward),
                                     (630, "Reverse", reverse(word), points[::-1], backward)]:
        turns = decisions(p)
        s = summarize(disks)
        out.append(f'<g transform="translate({left} 0)">')
        out.append(text(270, 125, f"{label}    {w}", min(20, 760/(len(w)+12)), weight=700))
        out.extend(map_panel(p, turns, disks))
        out.append(text(270, 515, f"{turns.count('compulsion')} forced   ·   {len(s.revisions)} revisions"
                                 f"   ·   Center travel {s.travel:.3f}", 17, weight=700))
        out.append(line([(15, 534), (525, 534)], GRID, 1))
        out.extend(timeline(turns, disks, s))
        out.append("</g>")
    out.append(text(600, 777, "Teal dots mark radius increases and visits to the final center. "
                    "Each timeline runs from its own entrance to its exit.", 15, color=MUTED))
    return "\n".join(out + ["</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--doors", help="draw one valid door string (default is four examples)")
    mode.add_argument("--through", type=int, help="exhaust all door strings up to this length")
    mode.add_argument("--symmetry", type=int, help="search for equal decision sequences without turn symmetry")
    parser.add_argument("--history", action="store_true", help="also print every registered prefix disk")
    args = parser.parse_args()
    if args.symmetry is not None:
        if args.symmetry < 1 or args.history:
            parser.error("use --symmetry with a positive length and without --history")
        exception = next(matching_walks(args.symmetry, exceptions_only=True), None)
        print(f"Exception   {exception}" if exception else f"No exception through {args.symmetry} rooms")
        return
    if args.through is not None:
        if args.through < 1 or args.history:
            parser.error("use --through with a positive length and without --history")
        survey(args.through)
        return
    for word in EXAMPLES if args.doors is None else [args.doors]:
        try:
            points, forward, backward = describe(word, args.history)
        except ValueError as error:
            parser.error(str(error))
        name = word if len(word) <= 190 else str(len(word))
        output = output_path(f"run-{name}-reversal.svg")
        output.write_text(svg(word, points, forward, backward), encoding="utf-8")
        print(output)


if __name__ == "__main__":
    main()
