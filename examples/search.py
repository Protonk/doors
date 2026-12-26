"""Enumerate small runs, compare two fits, and find the closest walk to a curve."""

import argparse

from examples.approximate import PURPLE, LEFT, WIDTH, grid, path, traces
from examples import output_path
from doors_core.search import catalog, nearest, wins
from doors_core.strip import Strip
from doors_core.targets import chords, mitchell
from doors_core.thickness import profile
from doors_core.walk import place
from examples.unroll import text


def mitchell_svg(result):
    rms, word, bias, shape = result
    p = profile(Strip(place(word)))
    actual, target, errors = traces(p, chords(mitchell, 128))
    red = "#c03651"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="660" '
        'viewBox="0 0 1200 660" font-family="Helvetica, Arial, sans-serif">',
        f'<title>Closest walk to the Mitchell error · {word}</title>',
        '<rect width="100%" height="100%" fill="white"/>',
        text(50, 48, "Can a walk trace the logarithm error?", 30, "start", weight=700),
        text(50, 86, f"{len(word)} rooms  ·  {word}  ·  Fixed orientation  ·  128 target segments", 18, "start"),
        text(50, 165, "Thickness", 18, "start", PURPLE, 700),
        text(50, 196, "Mitchell error", 18, "start", red, 700),
        text(50, 220, "Scaled to peak at 1", 15, "start"),
        grid(365, 230, [0, .5, 1], 8),
        path(actual, 365, 230, PURPLE, 3),
        path(target, 365, 230, red, 2.5),
        text(50, 458, "Walk − target", 18, "start", weight=700),
        text(50, 494, f"RMS   {rms:.4f}", 17, "start"),
        text(50, 522, f"Bias   {bias:+.4f}", 17, "start"),
        text(50, 550, f"Centered   {shape:.4f}", 17, "start"),
        grid(495, 90, [-1, 0, 1], 8),
        path(errors, 495, 90, PURPLE, 2.5),
    ]
    for i in range(5):
        out.append(text(LEFT + WIDTH*i/4, 614, f"{90*i}°", 16))
    out.append(text(LEFT + WIDTH/2, 647, "One turn maps to the input interval [0, 1]", 16))
    return "\n".join(out + ["</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="*", default=list(range(1, 15)),
                        help="room counts to exhaust (default 1 through 14)")
    parser.add_argument("--knots", type=int, default=8)
    parser.add_argument("--joint", action="store_true",
                        help="fit the periodic line and offsets together")
    parser.add_argument("--half-step", action="store_true",
                        help="shift the fit grids by half a coarse interval, keeping the target fixed")
    args = parser.parse_args()
    k = args.knots
    if min(args.n) < 1 or k < 2:
        parser.error("use at least one room and two knots")
    print(f"{k} knots + {k} offsets vs {2*k} knots. Wins count door strings.")
    print("Joint fit." if args.joint else "Line frozen before fitting offsets.")
    if args.half_step:
        print(f"First knot at {180/k:g}°.")
    print("Target is the unit-peak Mitchell error with 128 linear segments.")
    print(" n  runs  profiles   table   finer   ties  table wins with jump    nearest          RMS     bias    shape")
    matches = []
    total = table_wins = 0
    for n in args.n:
        runs = catalog(n)
        counts = wins(runs, k, half_step=args.half_step, joint=args.joint)
        matches.append(nearest(runs, mitchell))
        rms, word, bias, shape = matches[-1]
        table, finer, ties = [counts[w, True] + counts[w, False] for w in ("table", "finer", "tie")]
        table_wins += table
        total += sum(counts.values())
        print(f"{n:2} {sum(counts.values()):5} {len(runs):9} {table:7} {finer:7} {ties:6} "
              f"{counts['table', True]:21}    {word:<14} {rms:.4f}  {bias:+.4f}  {shape:.4f}")
        unresolved = counts["unresolved", True] + counts["unresolved", False]
        if unresolved:
            print(f"   {unresolved} comparisons below numerical resolution")

    print(f"Table wins   {table_wins} of {total} strings")
    best = min(matches)
    output = output_path(f"run-{best[1]}-match.svg")
    output.write_text(mitchell_svg(best), encoding="utf-8")
    print(f"Closest among the lengths searched   {output}")


if __name__ == "__main__":
    main()
