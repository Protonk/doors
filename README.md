# Doors

Doors explores walks through square rooms on a grid. Enter facing north,
turn left or right in each room, and leave without revisiting a square.
The last letter in a door string is the turn that takes you out.

Two walks can cover the same fraction of their enclosing disks and leave
different gaps. Cut the disk along the rightward ray and unroll it into
a strip. Each column shows one direction from the center. Add up the
occupied lengths in each column to get a curve called the thickness.

## Draw a walk

Run these commands from the repository root with Python 3.8 or later.
Only the standard library is needed.

```sh
python3 doors.py 32 --seed 42
python3 unroll.py 32 --seed 42
```

Open `run-32-42.svg` and `run-32-42-strip.svg` in a browser. The second
drawing shows the same walk, its gaps, and the strip. To try a specific
walk, run `python3 unroll.py --doors LLRRLLRRLLR`. The [strip notes](docs/STRIP.md)
pair it with another eleven-room walk of the same diameter.

## Walk it backwards

Run `python3 reversal.py --doors LLRLLRLLRLR --history` to see the same
rooms from both ends. The [reversal notes](docs/REVERSAL.md) compare
forced turns, changes to the enclosing circle, and when a walker can
know that the circle is final.

## What can a disk history hide?

[Cantor the appraiser](docs/CANTOR.md) reports the exact enclosing disk
after each arrival. Two paths can produce the same reports in both
directions. Open the [local experiment](docs/figures/cantor.html) and
try leaving the first room out of his calculation. Run
`python3 cantor.py --message 1011001 --html run-cantor.html` to make a
standalone page with another message, or `python3 cantor.py --check`
to reproduce the fork count and [sparse recovery checks](docs/SENSING.md).

## Explore the strip

You can fit a curve to a walk or start with a curve and look for a walk
that follows it. The search and construction examples use the Mitchell
logarithm error, `log₂(1 + x) − x`, scaled to peak at 1 over one turn.

| Command | What to look for |
|---|---|
| `python3 compare.py 8 11` | How much the gaps vary among walks of the same length and diameter. |
| `python3 approximate.py 32 --seed 42` | Where a piecewise linear fit improves when you add a correction table. |
| `python3 search.py 8 11` | Which eight- and eleven-room walks come closest to the target curve. |
| `python3 convergence.py --rooms 10000 50000 200000` | How root mean square (RMS) error changes with the room count. |
| `python3 worst.py --rooms 50000` | Which direction has the largest error for each of two constructions. |

The scripts write drawings to the current directory as `run-*.svg`.
Use `--help` on any script for its options. Keep `compare.py` and
`search.py` to short walks since they enumerate every door string.

- Add `--joint` to `approximate.py` or `search.py` to [fit the line and
  offsets together](docs/APPROXIMATION.md#what-does-freezing-the-line-cost).
  By default the line stays fixed while the offsets are fitted.
- Run `python3 worst.py --neighbors --rooms 15250 230396` to
  [compare nearby slab heights](docs/UNIFORM.md#trying-the-neighboring-heights).
  The table shows one case where the smaller boundary shift hurts and
  one where it helps.

## Repository layout

- The Python scripts at the root handle command-line arguments, reports,
  and SVG drawings.
- [doors_core/](doors_core/) contains the calculations. Start with
  [walk.py](doors_core/walk.py) for the rules, [fit.py](doors_core/fit.py)
  for fitting, or [weave.py](doors_core/weave.py) for constructing walks.
- [docs/](docs/) explains the [fitting experiments](docs/APPROXIMATION.md)
  and the bounds on [RMS error](docs/LIMIT.md) and [worst error](docs/UNIFORM.md).
- [tests/](tests/) contains the Python tests and [reference cases](tests/cases.json).
  The [porting notes](docs/PORTING.md) explain how to check another
  implementation against the same cases.

## Run the checks

```sh
python3 -m unittest
python3 -m doctest README.md docs/*.md
```
