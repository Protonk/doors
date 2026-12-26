# Doors

A few Python scripts for exploring walks on a square grid. In each room
you turn left or right. You can't revisit a square, even on the way out.

Two walks can cover the same fraction of their enclosing disks and leave
quite different gaps. To see where the gaps are, cut the disk along the
rightward ray and unroll it into a strip. Each column shows one direction
from the center.

## Try it

Use Python 3.8 or later. Everything runs with the standard library.

```sh
python3 doors.py 32 --seed 42
python3 unroll.py 32 --seed 42
```

Open `run-32-42.svg` and `run-32-42-strip.svg` in a browser. To draw a
particular walk, try `python3 unroll.py --doors LLRRLLRRLLR`.

## Notes

- [Reading the strip](docs/STRIP.md) compares two eleven-room walks and explains the coordinates.
- [Fitting a curve](docs/APPROXIMATION.md) looks at how much of each column the rooms occupy.
- [Building a walk](docs/LIMIT.md) starts with a curve and tries to follow it on average.
- [Checking every ray](docs/UNIFORM.md) looks at the largest error in any direction.

To try fitting a line and its corrections together, run `python3 search.py --joint`.
To compare nearby slab heights, run `python3 worst.py --neighbors --rooms 15250 230396`.

Run `python3 -m unittest` to check the examples and geometry.

The scripts here handle the command line and drawings. The calculations
live in [doors_core](doors_core). The [porting notes](docs/PORTING.md)
describe the modules and [reference cases](tests/cases.json).
