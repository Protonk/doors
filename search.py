"""Enumerate small runs, compare two fits, and find the closest walk to a curve."""

import argparse
from collections import Counter, defaultdict
from math import log, log2, sqrt
from pathlib import Path

from approximate import PURPLE, LEFT, WIDTH, grid, path, traces
from doors import place, valid_runs
from fit import cells, experiment, score
from strip import Strip
from thickness import has_jump, profile
from unroll import text


def catalog(n):
    """One key per distinct angular thickness, keeping all door strings."""
    runs = defaultdict(list)
    for word, rooms in valid_runs(n):
        runs[profile(Strip(rooms))].append(word)
    return runs


def wins(runs, count=8, *, half_step=False):
    """Compare equally many stored numbers, weighting each valid string once."""
    counts = Counter()
    for p, words in runs.items():
        _, _, table, finer = experiment(p, count, half_step=half_step)
        diff = table.rms - finer.rms
        winner = "tie" if abs(diff) < 1e-10 else "table" if diff < 0 else "finer"
        counts[winner, has_jump(p)] += len(words)
    return counts


def mitchell(x):
    """Logarithm minus its endpoint chord, scaled to unit peak."""
    peak = 1 / log(2) - 1
    return (log2(1 + x) - x) / (log2(1 + peak) - peak)


def chords(target, steps):
    if steps < 1:
        raise ValueError("use a positive number of target segments")
    ys = [target(i / steps) for i in range(steps + 1)]
    return list(zip(ys, ys[1:]))


def nearest(runs, target, steps=128):
    """Return RMS, a door string, mean bias and centered RMS for the best match."""
    lines = chords(target, steps)
    best = None
    for p, words in runs.items():
        rows = cells(p, steps)
        rms = score(rows, lines).rms
        bias = sum(c.mean - (a+b)/2 for c, (a, b) in zip(rows, lines)) / steps
        shape = sqrt(max(0., rms**2 - bias**2))
        if best is None or rms < best[0] - 1e-12:
            best = rms, words[0], bias, shape
    return best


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
    parser.add_argument("--half-step", action="store_true",
                        help="shift the fit grids by half a coarse interval, keeping the target fixed")
    args = parser.parse_args()
    k = args.knots
    if min(args.n) < 1 or k < 2:
        parser.error("use at least one room and two knots")
    print(f"{k} knots + {k} offsets vs {2*k} knots. Wins count door strings.")
    if args.half_step:
        print(f"First knot at {180/k:g}°.")
    print("Target is the unit-peak Mitchell error with 128 linear segments.")
    print(" n  runs  profiles   table   finer   ties  table wins with jump    nearest          RMS     bias    shape")
    matches = []
    for n in args.n:
        runs = catalog(n)
        counts = wins(runs, k, half_step=args.half_step)
        matches.append(nearest(runs, mitchell))
        rms, word, bias, shape = matches[-1]
        table, finer, ties = [counts[w, True] + counts[w, False] for w in ("table", "finer", "tie")]
        print(f"{n:2} {sum(counts.values()):5} {len(runs):9} {table:7} {finer:7} {ties:6} "
              f"{counts['table', True]:21}    {word:<14} {rms:.4f}  {bias:+.4f}  {shape:.4f}")

    best = min(matches)
    output = Path(f"run-{best[1]}-match.svg")
    output.write_text(mitchell_svg(best), encoding="utf-8")
    print(f"Closest among the lengths searched   {output}")


if __name__ == "__main__":
    main()
