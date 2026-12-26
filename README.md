# Doors

How much space does a run through two-door rooms take up?

Run with Python 3.8+ and the standard library.

```sh
python3 doors.py                 # 32 rooms, seed 42
python3 doors.py 8 --seed 14     # change the length and seed
python3 -m unittest -v           # includes exhaustive checks at n = 3, 4, 5, 8, 11
```

The default command prints the door sequence, diameter and share, and writes
`run-32-42.svg`. Open it in a browser. The numbers mark the first and last
rooms. Black bridges show the doors taken between rooms. The SVG title records
the seed and sequence, including the exit.

## What counts as a run?

Enter the unit square at (0, 0) facing north from (0, −1). Each L or R turns
you 90° and moves you one square. The last move takes you outside. Every
square in the sequence **entrance → n rooms → exit** must be distinct.
For example, `LRRL` and `LRRR` visit the same four rooms, but `LRRR` exits
into room 1 and is invalid.

The sampler flips n fair coins per attempt and discards the entire sequence
on any collision. This gives every valid string the same probability. Long
runs can take a while because most attempts fail.

**D** is the diameter of the smallest circle enclosing all four corners of
every room. **Share** is the fraction of its disk covered by rooms,
`n / (π D² / 4)`. The gaps in the drawing are only there to show passages.

## Ask a question

How many eight-room runs fit in a circle of diameter 5? In Python, from this
directory, enumerate all 256 door strings and measure the 68 valid ones.

    >>> from doors import diameter, measure, place, valid_runs
    >>> sum(diameter(rooms) <= 5 for doors, rooms in valid_runs(8))
    28

Use `place("LRRL")` to check a particular sequence. It returns the ordered
room centers or `None` for a blocked run. Pass the centers to `measure` for
the pair `(D, Share)`.
