# Doors

Doors explores walks through square rooms on a grid. Enter the unit square
at (0, 0) facing north from (0, −1). Each L or R turns you 90° and moves
you one square. The last move takes you outside. Every square in
**entrance → n rooms → exit** must be distinct. For example, `LLL` fails
because the last turn takes you back to the entrance at (0, −1).

What changes when you [walk backwards](#walk-it-backwards)? How much of
the route can you [reconstruct from the smallest enclosing disk](#what-can-a-disk-history-hide)
after each step? And what shapes can you see when you
[unroll the finished drawing](#explore-the-strip)?

The [Julia version](docs/JULIA.md) runs the numerical experiments with
exact rational geometry and optional interval bounds. Python still
provides the drawings and an independent implementation.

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

## Fill a disk

How much of its smallest enclosing disk can a walk cover? Run
`python3 solid.py` to [compare two walks](docs/figures/solid.svg) with
37,920 rooms each. Crossing the disk in pairs of rows raises the occupied
fraction from 75.50% to 96.90%. The [solid disk notes](docs/SOLID.md)
show why the best possible shortfall falls on the scale of 1/√n.
Use `python3 solid.py --rooms 50000` to check a particular length.

## Walk it backwards

**[The Doors Dozen](docs/figures/dozen.html)** plays twelve walks in a
loop. Each has the same two gates and the same final disk. In either
direction the walker visits 61 rooms, makes 12 compulsory turns and
sees 24 disk revisions. All 24 revision schedules differ.

![Twelve walks side by side with their reversals. The gold trails follow the disk centers.](docs/figures/dozen.gif)

Open the HTML file locally in a browser. It works offline. Press **M** to
meet at room 31, then switch silhouettes to compare the same arrival.
The [notes on the dozen](docs/REVERSAL.md#the-doors-dozen) explain the
selection and the gold trails.

Run `python3 reversal.py --doors LLRLLRLLRLR --history` to see the same
eleven rooms from both ends. The walker faces four compulsory turns
going out and two coming back. The enclosing radius follows exactly
the same sequence in both directions.

The [reversal notes](docs/REVERSAL.md) explain why the compulsory-turn
counts can never differ by more than two, and how long a walker can
have the final disk before knowing it is final.

## What can a disk history hide?

[Cantor the appraiser](docs/CANTOR.md) reports the center and squared
radius of the smallest disk enclosing all rooms visited so far. A walker
can encode a binary message in a series of detours. Every message of
the same length gives the reader identical reports, even from both ends.
Leave the first room out of Cantor’s calculation and the reader can
recover every bit from one direction.

![One walk with two sets of center heights. Omitting room 1 reveals the message 101100100101.](docs/figures/cantor.svg)

Open [the experiment](docs/figures/cantor.html) in a browser from a local
checkout. At visit 13, toggle **Forget the first room**. Step through
visit 16 to see when the two disks agree again. To make a standalone
page with your own message, run

```sh
python3 cantor.py --message 1011001 --html run-cantor.html
```

The [measurement notes](docs/SENSING.md) ask how few reports the reader
needs and what happens when measurements are noisy. Run
`python3 cantor.py --check` to reproduce the short-walk enumeration
and test both instruments on all 2,081 messages with at most two
upstairs detours among 64.

## Explore the strip

Two walks can cover the same fraction of their enclosing disks and leave
different gaps. Cut the disk along the rightward ray and unroll it into
a strip. Each column shows one direction from the center. Add up the
occupied lengths in each column to get a curve called the thickness.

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

## When can rounding change a walk?

Two blocks grow exactly at a threshold of 52/11833. Lower the target by
2⁻⁸⁰ and the walk loses 32 rooms. Both targets round to the same Float64.
After [setting up Julia](docs/JULIA.md), reproduce the comparison with

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/doors.jl threshold
```

## What can a correct answer hide?

A sum of 65 positive numbers can give exactly the same 64 rounded
results in more than a quintillion evaluation orders. Which additions
were inexact? The [diagnostics notes](docs/DIAGNOSTICS.md) show how
that record can encode a walk.

In [Which corner tried twice?](docs/figures/diagnostics.html), Cantor
keeps every room. A verifier checks that all four corners fit. Change
its starting precision and watch a hidden message appear and disappear
while every answer stays correct.

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/doors.jl diagnostics 1011001
```

## Repository layout

- The Python scripts at the root handle command-line arguments, reports,
  SVG drawings and the standalone Cantor page.
- [doors_core/](doors_core/) contains the calculations. Start with
  [walk.py](doors_core/walk.py) for the rules and exact disks,
  [reversal.py](doors_core/reversal.py) for the two directions,
  [cantor.py](doors_core/cantor.py) for observations and decoding,
  [fit.py](doors_core/fit.py) for fitting, or [weave.py](doors_core/weave.py)
  and [solid.py](doors_core/solid.py) for constructing walks.
- [julia/](julia/) contains the Julia project, manifest, command-line
  experiments and tests. [dozen.jl](julia/dozen.jl) precomputes the animation.
  The [numerical notes](docs/JULIA.md) explain
  the distinction between estimates and certified comparisons.
- [docs/](docs/) explains the [fitting experiments](docs/APPROXIMATION.md)
  and the bounds on [RMS error](docs/LIMIT.md) and [worst error](docs/UNIFORM.md).
- [tests/](tests/) contains the Python tests and [reference cases](tests/cases.json).
  The [porting notes](docs/PORTING.md) explain how to check another
  implementation against the same cases.

## Run the checks

```sh
python3 -m unittest
python3 -m doctest README.md docs/*.md
python3 -m tests.transcripts --check
julia +1.13.5 --project=julia --startup-file=no --threads=1 -e 'import Pkg; Pkg.instantiate(); Pkg.test()'
```
