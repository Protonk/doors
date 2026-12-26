# Shared checks

Run from the repository root. The Python tests here compare the reference
with portable cases, published figures, instrument data and the paper.
Unit tests live with [Python](../python/tests/), [Julia](../julia/test/)
and the [browser instruments](../instruments/tests/).

```sh
python3 -m unittest discover
python3 -m tests.transcripts --check
python3 tools/cases.py --python-only
```

[Julia checks](../docs/JULIA.md#coordinates-and-checks) include a
turn-by-turn comparison of ten large walks. With the [formalization
dependencies](../docs/FORMALIZATION.md) installed, `tools/check_formalization.sh`
also audits the Lean results, replays the kernel checks and compares
the twelve [arithmetic cases](lean-cases.json) across all three languages.
These are finite comparisons.

## Disk transcripts

[transcripts.json](transcripts.json) records forward, reverse and omission
histories. Each report lists x, y and squared radius as rational strings.
An empty obligation gives JSON null. Witnesses list visit numbers for
each minimal support. To regenerate the file from Python, omit `--check`
from the transcripts command.

## Reading [cases.json](cases.json)

Use `python3 -m unittest tests.test_cases`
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
