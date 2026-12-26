# Porting Doors

The scripts at the repository root handle arguments, console output and
SVG drawing. The calculations live in [doors_core](../doors_core).
You can check another implementation against [cases.json](../tests/cases.json)
without reproducing the drawings or Python's random number generator.

The [Julia implementation](JULIA.md) also checks complete registered disk
histories, including an omission. Each report in [transcripts.json](../tests/transcripts.json)
lists x, y and squared radius as rational strings. An empty obligation gives
JSON null. The witnesses list visit numbers for each minimal support.
Run `python3 -m tests.transcripts --check` to verify the file or omit
`--check` to regenerate it from Python.

## Suggested order

1. Start with `walk.py`. A door string includes the final exit turn.
   Room centers begin at (0,0), facing north. A blocked string fails as
   a whole. The [strip notes](STRIP.md) give the rules and coordinates.
2. Compute the smallest circle around **all square corners**. Use
   `strip.py` to partition the rays and sum the areas before and between
   hits. Check the exact examples first.
3. In `thickness.py`, angles start due east and increase counterclockwise.
   Arc endpoints are in radians. Target functions in `targets.py` take
   turns. The integrals in `fit.py` use the local coordinate within each
   cell. The [fitting notes](APPROXIMATION.md) explain the experiments
   in `search.py`.
4. For large runs, `weave.py` stores a physical center (x+½, y) as (x, y).
   The known disk center in stored coordinates is (−½, 0). Equal block
   scores keep slab order, then increasing local column before reflection.
   See [the walk construction](LIMIT.md) and [the worst-ray check](UNIFORM.md)
   for how to reproduce the measurements in `worst.py`.
5. For a [solid disk](SOLID.md), use `solid.py` in the same stored frame.
   Compare integer squared diameter costs, breaking ties by smaller
   absolute join height. Reserve the first square for the entrance.

## Reading the cases

Run commands from the repository root. Use `python3 -m unittest tests.test_cases`
to check only the portable examples.

- `blocked` lists invalid strings. In `walks`, optional `rooms` lists the
  visited centers in order, excluding the entrance and exit.
- Strings for center coordinates, squared diameter and gap areas are exact
  rational numbers in lowest terms. Areas use square room units.
- `east_limits` lists clockwise and counterclockwise limits at the cut.
  `closed_east` measures the union on the ray itself.
- `rms_8` gives the constant, eight-knot line, line with eight offsets
  fitted afterward, and sixteen-knot line, in that order. The first knot
  is due east. Allow an absolute difference of 10⁻⁹.
- `solid` gives exact squared diameters and squared radii of the largest
  **concentric** disks completely covered by rooms. These include a trim
  of 15 squares, an untrimmed end, and a change in band count.
- `mitchell` uses the default length selection for the unit-peak target
  unless `neighbors` is true. In that case use the smallest radius shift
  among the default and the two feasible adjacent heights, skipping
  unavailable heights. Check them in default, lower, higher order.
  Allow 0.000002 for the worst absolute error and 0.001° for its direction.
