"""Compare Cantor's histories, check the instruments and build the offline experiment."""

import argparse
import json
from itertools import combinations
from pathlib import Path

from doors_core.cantor import (
    appraise, candidates, check_instrument, counters, decode, forks, hallway, message,
    recover_pair, samples, signal, travel, weights,
)
from doors_core.reversal import supports
from doors_core.walk import place
from examples import OUTPUT
from examples.reversal import GRID, MUTED, PURPLE, TEAL, dot, line, text

FIGURES = Path(__file__).resolve().parents[1] / "docs" / "figures"
DEFAULT = "101100100101"


def check():
    print("Visit  Free forks  Equal centers   (first step east, gates relaxed)")
    for k in range(3, 14):
        total, ties = forks(k)
        print(f"{k:5}  {total:10}  {ties:13}")
    count, matches = check_instrument()
    print("Counter supports recovered", count)
    for active in matches:
        heights = samples(appraise(place(message(signal(active))), [1]))
        totals = counters(decode(heights))
        print(active, "gives", totals)
    print("Positive screen", candidates(totals))
    a, b = weights()
    checked = 0
    for k in range(3):
        for active in combinations(range(64), k):
            first = sum(a[i] for i in active)
            total = first + sum(b[i] for i in active)
            if recover_pair(first, total) != active:
                raise AssertionError(active)
            checked += 1
    print("Two-height supports recovered", checked)


def describe(bits):
    word = message(bits)
    rooms = place(word)
    reference = place(message([0]*len(bits)))
    print(len(word), "rooms", word)
    for label, step in (("Forward", 1), ("Reverse", -1)):
        full = appraise(rooms[::step])
        skip = appraise(rooms[::step], [1])
        print(label, "agrees with every disk of the zero message",
              full == appraise(reference[::step]))
        print("  Omit first   Y", " ".join(map(str, samples(skip))))
        print("  Decoded in encounter order", "".join(map(str, decode(samples(skip)))))
    if len(bits) == 64:
        print("Counters", counters(decode(samples(appraise(rooms, [1])))))
    print("Hallway", hallway(bits))
    hall = place(hallway(bits))
    for label, step in (("Forward", 1), ("Reverse", -1)):
        d, a, b = travel(appraise(hall[::step]))
        print(f"{label}   displacement {d}   travel {a}   excess {b}")


def frames(rooms, skip):
    data = []
    for k, disk in enumerate(appraise(rooms, range(1, skip+1)), 1):
        if disk is None:
            data.append(None)
            continue
        (x, y), r2 = disk
        # Prefer a pair using the newest room when certificates tie.
        s = min(supports(rooms[skip:k], disk), key=lambda p: (len(p.corners), -max(p.rooms)))
        data.append([str(x), str(y), str(r2), [list(map(float, p)) for p in s.corners]])
    return data


def figure_data(bits):
    """Use Python for all geometry. The browser draws and switches readings."""
    pair = []
    for bit in (1, 0):
        rooms = place(message([bit]))
        pair.append(dict(rooms=rooms, frames=[frames(rooms[::step], skip)
                                              for step in (1, -1) for skip in (0, 1)]))
    hall = place(hallway([0]*3))
    traces = []
    for step in (1, -1):
        disks = appraise(hall[::step])
        traces.append(dict(centers=[list(map(float, c)) for c, _ in disks],
                           travel=[list(map(float, travel(disks[:k])))
                                   for k in range(1, len(hall)+1)]))
    rooms = place(message(bits))
    channels = [[float(y) for y in samples(appraise(rooms[::step], omit))]
                for step in (1, -1) for omit in ((), (1,))]
    return dict(pair=pair, hall=hall, traces=traces, rooms=rooms, channels=channels)


def data_script(bits):
    return "const experiment = " + json.dumps(figure_data(bits), separators=(",", ":")) + ";\n"


def message_svg():
    """A static companion for readers viewing the notes on GitHub."""
    data = figure_data(tuple(map(int, DEFAULT)))
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="475" '
           'viewBox="0 0 1080 475" font-family="Helvetica, Arial, sans-serif">',
           '<title>One message, two center histories sampled in the same places</title>',
           '<rect width="1080" height="475" fill="white"/>',
           text(540, 37, "One walk, two obligations", 26, weight=700)]
    rooms = [(75+30*x, 155-30*y) for x, y in data["rooms"]]
    out.append(line(rooms, PURPLE, 8))
    for x, y in rooms:
        out.append(f'<rect x="{x-14}" y="{y-14}" width="28" height="28" rx="3" fill="{PURPLE}"/>')
    out.append(text(75, 161, "1", 16, color="white", weight=700))
    out.append(text(182, 204, "Visit", 16, "end", MUTED))
    out.append(text(182, 451, "Reader gets", 17, "end", TEAL))
    for i, title in enumerate(("Every room", "Omit room 1")):
        y = 289+116*i
        out.append(text(135, y-21, title, 17, "end", weight=700))
        for h in (1, 1.5):
            v = y-92*(h-1)
            out.extend([text(182, v+5, h, 15, "end", MUTED), line([(195, v), (885, v)], GRID, 1.5)])
        for j, h in enumerate(data["channels"][i]):
            x = 210+60*j
            v = y-92*(h-1)
            if i == 0:
                out.append(text(x, 204, 13+4*j, 16, color=MUTED))
            else:
                out.append(text(x, 451, int(2*(h-1)), 21, color=TEAL, weight=700))
            out.extend([line([(x, y), (x, v)], TEAL, 3), dot(x, v, 7, TEAL, "white", 2)])
    return "\n".join(out+["</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="count forks and test both instruments")
    parser.add_argument("--message", default=DEFAULT, help="a nonempty string of zeros and ones")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--html", type=Path, nargs="?", const=OUTPUT / "run-cantor.html",
                        help="write a standalone page (default: out/run-cantor.html)")
    output.add_argument("--figures", action="store_true", help="rebuild the companion data in docs")
    args = parser.parse_args()
    if not args.message or set(args.message)-set("01"):
        parser.error("expected a nonempty binary message")
    bits = tuple(map(int, args.message))
    if args.check:
        check()
    describe(bits)
    if args.html:
        template = (FIGURES/"cantor.html").read_text(encoding="utf-8")
        html = template.replace('<script src="cantor-data.js"></script>',
                                "<script>"+data_script(bits)+"</script>")
        args.html.parent.mkdir(parents=True, exist_ok=True)
        args.html.write_text(html, encoding="utf-8")
        print(args.html)
    if args.figures:
        (FIGURES/"cantor.svg").write_text(message_svg(), encoding="utf-8")
        (FIGURES/"cantor-data.js").write_text(data_script(tuple(map(int, DEFAULT))), encoding="utf-8")


if __name__ == "__main__":
    main()
