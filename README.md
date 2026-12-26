# Doors

**When two runs occupy the same fraction of their enclosing circles, how
differently can they occupy it?**

Use Python 3.8+ with the standard library.

```sh
python3 doors.py                 # Draw 32 rooms with seed 42
python3 unroll.py                # Unroll the same run
python3 compare.py 8 11          # Compare all valid runs at each length
python3 approximate.py           # Fit the occupied thickness and plot the errors
python3 search.py                # Compare fits and find a walk for a target curve
python3 convergence.py           # Construct large walks and plot their RMS errors
python3 worst.py --rooms 50000   # Compare worst angular errors at a fixed length
python3 -m unittest -v
```

Open `run-32-42.svg` and `run-32-42-strip.svg` in a browser. Both drawing
commands accept a room count and seed, e.g. `python3 unroll.py 8 --seed 14`.

For the approximation experiment, see [What is the strip correcting?](APPROXIMATION.md).
It covers the simplest baseline, where the error goes, and a reverse search
for a run that follows a given function.

**Is there a positive error floor?** No. One connected walk can approximate
any continuous periodic target in [0,1] on **every ray** as the room count
grows. The [first construction](LIMIT.md) controls RMS error but leaves a
spike near due east. [Moving one join and filling inward](UNIFORM.md)
controls the worst error too. Open `run-convergence.svg` and
`run-worst-50000.svg` after running the commands above.

## First comparison

Take the 72 valid eleven-room sequences with squared diameter 40. Their
rooms all occupy **35.01%** of the enclosing disk. Draw these two extremes.

```sh
python3 unroll.py --doors LLRRLLRRLLR
python3 unroll.py --doors RRLRLRRLRLR
```

From the disk center, extend each ray to the farthest room it hits. Fill
any empty space along the way. Rays that miss every room add nothing.
The first run needs **zero** extra area. The second needs **three square
units**, another 9.55% of the disk.

Even equal added areas can hide a difference. In these two runs the diameter
is √41 and each adds half a square unit.

| Door string | Before the first hit | Between hits |
|---|---:|---:|
| `LLRLLRRLRRL` | 0 | ½ |
| `LRRLLRLRLLR` | ½ | 0 |

Run `python3 compare.py` to reproduce the search at 3, 4, 5, 8 and 11 rooms.
It tests all 2ⁿ strings for each length and groups valid ones by exact D².
Each row gives the minimum and maximum added area in square units, a split
into **before + between**, and an example for each. Ties favor the smallest
before area at the minimum and the largest at the maximum, then use door
string order. Counts include reflections and distinct valid exits.

## Read the strip

- **A** shows visit order. Bridges mark passages. White dots mark room
  corners on the smallest enclosing circle.
- **B** fills from the center to the last hit. Purple is occupied, gold
  precedes the first hit, and orange separates hits. Gray includes the
  space beyond the last hit and directions that miss the run entirely.
- **C** cuts the disk at the rightward ray and unrolls it counterclockwise.
  The two ends meet. Read a column from center to rim, top to bottom.
  The red ray highlights the same column in all three views. The room
  numbers along it describe spatial order, independent of the doors taken.

With radius R = D/2 and polar coordinates about the disk center, use

```text
x = θ / (2π)          y = 1 − r²/R²
```

The squared radius makes strip area equal to disk area divided by πR²,
since |dx dy| = r dr dθ / (πR²). The purple fraction is exactly
**Share = n / (πR²)**. Each room contributes equally.

[strip.py](strip.py) splits at every corner direction and the four axes.
Within each sector the order of walls is fixed. Two rays and a wall form
a triangle, so subtracting two triangle areas measures a band exactly.
The center, squared radius and these areas use fractions. The SVG samples the
curved boundaries. The approximation experiment integrates them using
floating-point arithmetic.

## What counts as a run?

Enter the unit square at (0, 0) facing north from (0, −1). Each L or R turns
you 90° and moves you one square. The last move takes you outside. Every
square in **entrance → n rooms → exit** must be distinct. For example,
`LRRL` and `LRRR` visit the same four rooms, but `LRRR` exits into room 1
and is invalid. Only consecutive rooms have a passage between them.

The sampler flips n fair coins per attempt and discards the entire sequence
on any collision. This gives every valid string the same probability. Long
runs can take a while because most attempts fail.

## Explore in Python

    >>> from doors import diameter, place, valid_runs
    >>> from strip import Strip
    >>> sum(diameter(rooms) <= 5 for doors, rooms in valid_runs(8))
    28
    >>> s = Strip(place("RRLRRLRR"))
    >>> print(4 * s.r2, s.occupied, s.before, s.between)
    20 8 1 0

`place` returns the ordered room centers or `None` for a blocked run.
`doors.measure(rooms)` returns the pair `(D, Share)`. For individual angular
sectors, `s.sectors` gives the bounding rays and `sector.bands` lists the
rooms in order of increasing distance from the center.
