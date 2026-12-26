# What is the strip correcting?

Start with one number per angle. Add up the lengths of the purple intervals
in a strip column, skipping the gaps. Call this thickness `f(x)`, where
`x = θ/(2π)` runs from 0 to 1. Its mean is Share. This loses the locations
of the individual bands and the order of the doors.

The command lines and drawing names below refer to the
[archived experiments](HISTORY.md#replay). The numerical routines and
their checks are still part of the Python reference.

## How simple a baseline works?

```sh
python3 -m examples.approximate                         # 32 rooms, seed 42
python3 -m examples.approximate 32 --seed 42 --knots 4  # try a smaller table
python3 -m examples.approximate --doors LRRLLRRLLRRLLR # the rectangle below
```

Open `run-32-42-fit-8.svg`. The top plot shows thickness and two estimates.
The four rows below show signed error on the same scale. Positive means
the estimate falls short. Shading marks the intervals with largest mean
squared error (MSE) within each row. The last row uses half-width intervals.

| Estimate | RMS error | MSE removed relative to Share |
|---|---:|---:|
| Share | 0.240642 | 0% |
| 8 linear knots | 0.131105 | 70.32% |
| 8 knots + 8 offsets | 0.111299 | 78.61% |
| 16 linear knots | 0.080568 | 88.79% |

Share is the best constant under squared error. A periodic broken line
with eight equally spaced knots captures most of the variation. To correct
it, freeze the line and add the **mean residual** in each 45° interval.
This preserves the overall mean and zeros the average error in every
interval. The final 45° still carries 36.14% of the remaining squared error.

Spending the same 16 stored values on a finer line works better here.
This compares storage only. The offsets have a zero-sum constraint and
are fitted after the line. They can introduce jumps. All fits are
unclipped so overshoots above 1 or below 0 stay visible.

## When does the correction table win?

```sh
python3 -m examples.search                # all lengths from 1 to 14
python3 -m examples.search --half-step    # shift the first knot from 0° to 22.5°
python3 -m examples.search 8 11 --knots 4 # a smaller search
```

The default search counts all 3,080 valid strings, including distinct
exits. Freezing the line first, the table wins 238 times. In 236 of these runs the thickness itself
has a jump. A jump can occur when the ray from the disk center lies along
a room wall. At other angles the ray can change walls at a corner, but
the distances on either side converge to the same value. Here a jump
means unequal one-sided limits. The catalog and RMS fit use the
open-sector profile. [Isolated wall-ray spikes](STRIP.md#when-a-ray-follows-a-wall)
do not affect either one.

The other two strings trace the same **2 × 7 rectangle**. Its continuous
thickness is `min(4 sec² θ, 49 csc² θ) / 53`, using the limiting values at
the axes. The table wins narrowly, 0.076617 RMS against 0.076801. Moving
the first knot by half a coarse interval raises the table error to
0.101608. The fine grid is unchanged up to relabeling. Across the full
search the shifted table wins 98 times. The apparent advantage depends
on how the grid lines up with the rooms.

## What does freezing the line cost?

Use `--joint` to fit the periodic line and the offsets together. This
changes the third row of the fit. The other three stay the same.

```sh
python3 -m examples.approximate --joint
python3 -m examples.search --joint
python3 -m examples.search --joint --half-step
```

Here are the table wins against the same sixteen-knot line out of 3,080
strings. Shifting the grid helps the joint fit win more often.

| How the eight offsets are fitted | First knot at 0° | First knot at 22.5° |
|---|---:|---:|
| After freezing the line | 238 | 98 |
| Together with the line | 874 | 970 |

For the 2 × 7 rectangle, the joint fit wins on both grids. Its RMS errors
are 0.074191 and 0.072501 respectively. The finer line still wins for
the 32-room example.

To reproduce the fit, write each cell's line as mᵢ + sᵢ(t − ½) with
0 ≤ t ≤ 1. The offset lets mᵢ equal the cell mean. The least-squares
slope is 12 times the cell integral of (t − ½)f(t). For the underlying
periodic line to close, its slopes must sum to zero. Subtract their
average from every slope. This is optimal because all cells have the
same width. The combined fit has eight independent means and seven
independent slopes. It can jump at cell boundaries.

## Can we walk a given curve?

The same search ranks runs against the Mitchell logarithm error
`log₂(1+x) − x`, scaled to peak at 1. Here x is the fraction of a full
turn, with due east fixed at zero. There is no fitted phase, gain or
vertical offset. The drawing `run-LRLRRLRRL-match.svg` compares the closest
walk with the target and shows the signed residual.

The nine-room run **LRLRRLRRL** has RMS error 0.2065. It misses some of
the target just because its Share is smaller. The mean difference is
−0.0928 and the remaining centered RMS is 0.1844. The columns labeled
`bias` and `shape` obey `RMS² = bias² + shape²`.

The target uses 128 straight segments. Repeating with 512 gives the same
winner. For this target the maximum interpolation error is at most
0.000128 at 128 segments, using max |g″| / (8 × 128²) for the normalized
target g. The next distinct profile scores 0.2423. These results apply
to the lengths and orientation searched.

To supply another function, give `nearest` a callable on [0, 1]. The
target should use the same scale as thickness. For example, try the
square-root chord error, scaled to unit peak.

    >>> from math import sqrt
    >>> from python.doors_core.search import catalog, nearest
    >>> def error(x):
    ...     return sqrt(1+x) - 1 - (sqrt(2)-1)*x
    >>> peak = 1 / (4*(sqrt(2)-1)**2) - 1
    >>> rms, word, bias, shape = nearest(catalog(9), lambda x: error(x)/error(peak))
    >>> word, round(rms, 4)
    ('LRLRRLRRL', 0.2087)

## Which functions can a walk produce?

Within each sector, a vertical wall at signed offset d from the center
has radius d/cos θ. Horizontal walls use sine. Squaring the radii,
subtracting inner from outer, then summing over rooms gives

```text
f(θ / 2π) = A sec² θ + B csc² θ.
```

The two coefficients are rational because all offsets and R² are rational.
[thickness.py](../python/doors_core/thickness.py) keeps the starting ray and coefficients at
each rule change. This gives a finite catalog at each length. For example,
the 68 eight-room strings give 25 distinct open-sector profiles with the
cut fixed. The form above is necessary. Which coefficient sequences a
valid walk can realize exactly at arbitrary lengths remains open.
For approximation, [the large-walk construction](LIMIT.md) shows that
all continuous periodic functions taking values in [0,1] lie in the RMS
closure of these profiles.

[fit.py](../python/doors_core/fit.py) cuts each rule at the fitting grid and integrates f,
t f and f² analytically in floating point, where t runs from 0 to 1
within one cell. These moments suffice to fit and score any line there.
The fit uses uniform angular weight. Plot resolution does not affect the
scores. The table entries change at fixed angles, unlike the wall rules
whose breakpoints are determined by corners.

## When the error gets very small

The integral of (f − line)² combines three terms that can nearly cancel.
For a single square with `python3 -m examples.approximate --doors L --knots 8192`,
the fine fit has RMS about 1.71 × 10⁻⁸ by direct integration of the
squared residual on short intervals. The moment calculation can even
give a negative mean squared error.

The scorer returns `rms=None` when the mean loss is no larger than
32 machine epsilons times the sum of the two mean squares, or no larger
than the magnitude of a negative cell loss. This is a warning about
numerical precision. It gives no certified error bound. The report skips
percentages and worst intervals for those rows, and the search counts
unresolved comparisons separately. Raw cell losses remain available
for diagnostics.
