# Python reference

Run these commands from the repository root with Python 3.8 or later.
The [calculations](doors_core/) and [examples](examples/) use the standard library.

```sh
python3 -m python.examples.walk 32 --seed 42
python3 -m python.examples.cantor --message 1011001 --html
python3 -m python.examples.certificate_compare
python3 -m unittest discover -s python/tests -t .
```

The first two examples write to `out/`. The third counts the distinct
flag histories of the same family under several acceptance rules.
[The experiment guide](../docs/EXPERIMENTS.md) has more examples.
Run `python3 -m unittest discover` for both unit and [integration tests](../tests/).

## Reading the code

- [Walk](doors_core/walk.py) starts at (0, 0) facing north. Its final turn
  crosses the exit. Both gates count for collisions. Only the rooms contribute
  corners to the enclosing disk.
- [Reversal](doors_core/reversal.py) and [Cantor](doors_core/cantor.py)
  build registered disk histories. [Certificates](doors_core/certificates.py)
  constructs the recovery words and compares the bounds from
  [outward binary arithmetic](doors_core/intervals.py).
- [Strip](doors_core/strip.py) partitions rays at square corners.
  [Thickness](doors_core/thickness.py) uses east as zero and increasing
  angles counterclockwise. Arc endpoints are in radians. [Targets](doors_core/targets.py)
  take turns. [Fit](doors_core/fit.py) integrates in a local coordinate
  running from zero to one in each cell.

## Coordinates for large walks

[Weave](doors_core/weave.py) stores physical (x + ½, y) as (x, y). The
disk center in that frame is (−½, 0). Equal block scores keep slab order,
then increasing local column before reflection. See [construction](../docs/LIMIT.md)
and [worst rays](../docs/UNIFORM.md).

[Solid disks](doors_core/solid.py) use the same frame. Compare integer
squared diameter costs, breaking ties by smaller absolute join height.
Reserve the first square for the entrance. The [shared cases](../tests/)
record the conventions for comparing results with Julia.
