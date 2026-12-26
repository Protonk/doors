# Reading a Doors strip

When two runs occupy the same fraction of their enclosing circles, how
differently can they occupy it?

## First comparison

Take the 72 valid eleven-room sequences with squared diameter 40. Their
rooms all occupy **35.01%** of the enclosing disk. Draw these two extremes.

```sh
python3 -m python.examples.unroll --doors LLRRLLRRLLR
python3 -m python.examples.unroll --doors RRLRLRRLRLR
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

In the [archived checkout](HISTORY.md#replay), run `python3 -m examples.compare`
to reproduce the search at 3, 4, 5, 8 and 11 rooms.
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

[strip.py](../python/doors_core/strip.py) splits at every corner direction and the four axes.
Within each sector the order of walls is fixed. Two rays and a wall form
a triangle, so subtracting two triangle areas measures a band exactly.
The center, squared radius and these areas use fractions. The SVG samples the
curved boundaries. The approximation experiment integrates them using
floating-point arithmetic.

## When a ray follows a wall

The open-sector profile describes the thickness between consecutive
corner rays. The two limits at a wall suffice for integration. To measure
the actual ray, take the union of the closed rooms touching it. Overlapping
intervals count once. This can give a larger value than either limit.

For example, `LLRLRRLRLLRRLRLLRLRL` has center (−5, −½) and R² = 125/4.
On the east ray the two rows cover positions {0,1,4,5} and {0,1,2,3,4},
measured from the center. Each side contributes 81/125 in the limit, but
the union covers positions 0 through 5 and has thickness 121/125. This
is an isolated spike. A jump requires unequal one-sided limits.

    >>> from python.doors_core.walk import place
    >>> from python.doors_core.strip import Strip
    >>> from python.doors_core.thickness import closed_axis, has_jump, profile
    >>> rooms = place("LLRLRRLRLLRRLRLLRLRL")
    >>> s = Strip(rooms)
    >>> has_jump(profile(s))
    False
    >>> print(*closed_axis(rooms, s.center, s.r2, axis=0))  # east and west
    121/125 121/125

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

    >>> from python.doors_core.walk import diameter, place, valid_runs
    >>> from python.doors_core.strip import Strip
    >>> sum(diameter(rooms) <= 5 for doors, rooms in valid_runs(8))
    28
    >>> s = Strip(place("RRLRRLRR"))
    >>> print(4 * s.r2, s.occupied, s.before, s.between)
    20 8 1 0

`place` returns the ordered room centers or `None` for a blocked run.
`python.doors_core.walk.measure(rooms)` returns the pair `(D, Share)`. For individual angular
sectors, `s.sectors` gives the bounding rays and `sector.bands` lists the
rooms in order of increasing distance from the center.
