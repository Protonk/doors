# How well can a turning walk fill a disk?

Ask for thickness **1 on every ray**. At 37,920 rooms the general
uniform weave covers 75.50% of its smallest enclosing disk. A walk in
pairs of rows covers **96.90%** at exactly the same length.

![Two 37,920-room walks at the same scale. The weave leaves gaps across the disk. The paired rows confine them to the rim.](figures/solid.svg)

**Result.** For the solid target, the best possible Share deficit,
RMS error and worst-ray error each have order **Θ(n^(−1/2))**. The
bounds hold at every sufficiently large room count, including the
entrance and exit rules. The constants are not claimed optimal.

The general weave loses order n^(−1/4) in Share even with every block
tall. Its ability to switch individual blocks on and off costs something
even when the target needs no switches. This answers the rate question
for the constant target. The [Mitchell rate](UNIFORM.md#the-remaining-gap)
remains open.

## Reproduce the comparison

```sh
python3 -m python.examples.solid
python3 -m python.examples.solid --rooms 37920 50000 230396
python3 -m unittest python.tests.test_weave tests.test_cases
```

The first command checks every twelve-letter word, compares odd slab
heights 7 through 61 and draws `out/run-solid.svg`. The table uses exact
capacities and disk sizes, so even the last row can be computed without
storing 42 million rooms. Both drawings use walks checked by replaying the
doors. The second command builds and checks each requested walk and
gives an upper bound on its worst deficit.

The best twelve-room Share is 12/(5π) ≈ **0.763944**, attained for
example by `LLRRLRRLRRLL`. That small walk beats the old b = 11
construction. The comparison below holds the number of rooms fixed
within each row. These are examples of the two algorithms.

| b | Rooms | Uniform weave Share | b × weave deficit | Paired rows Share |
|---:|---:|---:|---:|---:|
| 7 | 5,664 | 0.609451 | 2.733846 | 0.921614 |
| 9 | 16,252 | 0.692689 | 2.765802 | 0.954064 |
| 11 | 37,920 | 0.755043 | 2.694524 | 0.969016 |
| 21 | 549,436 | 0.877366 | 2.575307 | 0.991444 |
| 41 | 8,400,636 | 0.940149 | 2.453896 | 0.997722 |
| 61 | 41,906,876 | 0.960584 | 2.404392 | 0.999000 |

The [paired-row planner](../python/doors_core/solid.py) uses only integers
to decide which rooms to visit. It returns the exact squared radius.
Coordinates follow the weave convention, with disk center (−½, 0) in
stored coordinates. The first step into room 1 is north. Translate room
1 to (0,0) to get the usual Doors frame.

    >>> from python.doors_core.solid import solid_plan, inner_radius2
    >>> from python.doors_core.weave import check
    >>> rooms, r2 = solid_plan(37920).build()
    >>> len(check(rooms)), 4*r2
    (37920, Fraction(49825, 1))
    >>> 1 - inner_radius2(rooms)/r2
    Fraction(148, 1993)

The last calculation bounds the deficit **on every ray** by 148/1993,
about 0.07426. The nearest missing square gives the largest covered
concentric disk. Check missing edge neighbors only, since any route
from the interior to the complement meets a boundary edge or its
endpoint. The radius squared of that inner disk here is 46125/4.
Some rays can pick up more rooms after a gap.

Use `solid_plan(n)` for n ≥ 268. In `weave.at_length` a supplied
`mean=1` declares the solid target and selects this same construction.
A continuous function valued in [0,1] with mean 1 must equal 1
everywhere. The code trusts that declaration and skips sampling the
target. Keep an approximate mean distinct from an assertion of exact
unit mean. To study the general slabs at a particular b, including
the old all-tall case, use `weave(b, lambda _: 1, uniform=True)`.

## Why the grid costs at least order n^(−1/2)

Let R be the actual enclosing radius and f the squared radial
thickness of the occupied union. The [strip identity](STRIP.md)
and 0 ≤ f ≤ 1 give

```text
1 − Share = mean(1 − f) ≤ RMS(1 − f) ≤ sup(1 − f).
```

Take the center as origin. Throughout R/4 ≤ y ≤ R/2 the right boundary
x(y) = √(R²−y²) moves left at speed at least 1/√15 > 1/4. In a
whole horizontal grid row [a,a+1] inside this band, every occupied
unit square must fit even at the top. Its right edge is at most
x(a+1). The missed area on the right is at least

```text
∫ from a to a+1 of [x(y) − x(a+1)] dy ≥ 1/8.
```

The left gives another 1/8. There are at least R/4−2 ≥ R/8 whole
rows when R ≥ 16, regardless of center alignment. Thus the disk
loses at least R/32 in area. If Share ≥ ½, then R ≤ √(2n/π),
so the deficit is at least 1/(32√(2πn)). Smaller Share already
gives a constant lower bound. Since πR² ≥ n, the size restriction
holds for all sufficiently large n. Even an arbitrary collection
of grid squares faces this obstruction.

## A single walk attaining the rate

### Cross two rows at a time

For the proof, draw the walk before its final quarter-turn. Room
centers are (x,y+½) for integer x,y. Choose an odd m ≥ 11 and use
the horizontal lines z = −m, −m+2, …, m. Assign a positive odd
reach a to each line, the same at z and −z. Put alternate endpoints
on the left and right, starting on the left at the bottom.

Consider a crossing from −a to b in the band [z,z+2]. On the lower
row step east from −a to −a+1. Step north, east, south, east and
continue alternating vertical steps with east steps. There are a+b
east steps, an even number. The last one ends at b on the upper
row. For example a = 3 and b = 3 give

```text
x             −3  −2  −1   0   1   2   3
upper          ·   3   4   7   8  11  12
lower          1   2   5   6   9  10   ·
```

Every interior column has both squares. The next step is north into
the next band, which crosses west by reflection. Bands are disjoint.
The complete sweep uses 2(a+b) squares per crossing, or four times
each interior reach plus twice each end reach. The odd number of
bands makes opposite joins antipodal.

### The disk cost of one reach

For a join at absolute height z with reach a, the outside column
attains horizontal distance a+½ and vertical distance z+1. The next
column in reaches a−½ and z+2. These bound all corners on that side
of the adjacent bands and both bounds are attained on the side
farther from the equator. At the two poles just the end corner
matters. Thus the squared diameter cost about the origin is

```text
C(m,z,a) = max((2a+1)² + 4(z+1)², (2a−1)² + 4(z+2)²)    z < m
C(m,m,a) = (2a+1)² + 4m².
```

The largest cost gives the true squared diameter of the full sweep,
because each maximizing corner has its antipode. For the base sweep
choose the largest odd reaches satisfying C ≤ 4m²+9. Integer square
roots suffice. Reach 1 works everywhere, and the poles have exactly
that reach.

### A covered inner disk

The base covers the entire disk of radius m−5. Indeed, suppose a point
in that disk is beyond the occupied part of its row on one side.
For the join controlling that side we have |x| ≥ a−½, and z ≤ |y|+2.
Increasing its reach to a+2 would have all relevant corner distances
bounded by the length of

```text
(|x|+3, |y|+4).
```

That length is at most m by the triangle inequality. This contradicts
maximality of the chosen reach. Both rows of each band are contiguous,
so there is no other place to miss a point. The argument includes
grid edges by closure. Increasing reaches preserves coverage.

### Exact length with two surviving witnesses

Let N(m) be the base count. It increases strictly with odd m. At
m+2 the shared interior reaches can only increase, the old pole
reach 1 still fits, and two new outer bands are added. Also N(m)
is at least π(m−5)² by coverage. For n ≥ N(11) = 268 choose the
largest odd m with N(m) ≤ n.

Grow reflected pairs of reaches by 2 in order of the cost of the
next increase, breaking ties by smaller z. Each increase adds 16
squares, or 8 at the poles. Stop with the first increase that would
take the size **strictly above** n. If that increase is within ten
units of the poles (z > m−10), substitute the cheapest increase with
z ≤ m−10. Such a pair exists since m ≥ 11, and adds 16 squares.
The chosen final cost is at least every earlier cost.

Rotate the drawing counterclockwise by 90°. Use the first square as
the reserved entrance, so the first east step has become the required
north step. Keep the next n squares as rooms. There are at most 15
squares left over. Use the next one as exit, or if there are none
continue one step beyond the last band. In the rotated frame the
stored integer pair for (x,y+½) is (−y−1,x).

The first square and the trim affect only the outer two bands at
each end. Indeed the base reach at z = m−4 is at least 5 by
substitution, so those two bands together have at least
2(1+1)+2(1+5) = 16 squares. The two opposite corners of the final
increase survive, fixing the minimal disk exactly. The removed
squares have |y| ≥ m−4 before rotation, so the radius m−5 disk
survives too.

### The outer radius stays within a constant

Before the final substitution, the next cost needed is at most
4(m+2)²+9. To see this, allow the m-band sweep that budget. It
can copy all interior reaches of the m+2 base on their common
lines. The m+2 base has reach 1 at heights m and m+2, directly
from the cost formula. Replacing those two reaches on each side
by a single pole of reach 3 at height m preserves their total
count (4·1 + 2·1 = 2·3) and fits the budget. Thus the m-band
sweep can reach at least N(m+2) > n within this budget. The greedy
order exhausts increases by cost because each reach's costs increase.

A substituted increase moves its controlling corners horizontally by
only 2 from the previous layout. Consequently the final radius R
is at most √((m+2)²+9/4)+2 ≤ m+5. We have proved

```text
disk(m−5) ⊆ occupied union ⊆ disk(R),     R ≤ m+5.
```

The disks are concentric. On every ray, including rays along walls,
the deficit is at most 1−((m−5)/(m+5))². Since n is between
π(m−5)² and π(m+5)² this is O(n^(−1/2)). Combined with the row
lower bound this proves all three optimal orders.

## Where the old weave loses area

There is an asymptotic answer behind the finite table. For the
untrimmed, all-tall uniform weave,

```text
lim b(1 − Share) = 1 + 4/π ≈ 2.27324.
```

The 1 comes from incomplete blocks and the 4/π from the stepped
rim. Here is the calculation using the [slab notation](LIMIT.md).

Let M be the number of four-column blocks and S = 2b−2 the number
of slabs. Before shifting the middle join the total rectangular
body area is A = 4bM. An all-tall walk has

```text
n = 4(b−1)M + 2b(S−1) − 2.
```

In particular it loses four rooms per block relative to the
rectangles, up to O(b²) transfer rooms. Shifting the join by s
adds s times the width difference of the two central slabs, O(b)
since their outer reaches differ by O(1). This leaves the leading
terms unchanged.

To compute A, write q(t) = √(1−t²). For k = |j+1| replace each
reach Tⱼ by b² q((k+1)/b). The total absolute error in the reaches
is O(b). Indeed rounding costs less than four per reach. Inside the
square root the change is O(b²). Away from the last index the
difference of roots is therefore O(1/q((k+1)/b)), whose sum is O(b)
by comparison with the integral of 1/q. At the last index the root
is O(b), and the two central exceptions cost only O(1) each.

The two outer reaches have weight one and all the others weight
two in the sum of slab widths. Hence

```text
A = 2b³ [2 Σ from i=1 to b of q(i/b) − q(1/b) − q(1)] + O(b²).
```

The sum is bπ/4 − ½ + o(1). For completeness, the trapezoidal
sum with half weights at 0 and 1 differs from b times the integral
by o(1). On any fixed subinterval away from 1 the scaled error is
O(1/b) by bounded second derivative. On the remaining grid intervals
the scaled error is at most the total drop of q there by monotonicity,
which can be made arbitrarily small. Since q(0) = 1 and q(1) = 0,
converting to right endpoints subtracts ½.

Thus A = πb⁴ − 4b³ + o(b³), while the disk area is πb⁴ + O(b²).
Also 4M = A/b = πb³ + o(b³). Substituting in the room count gives
the claimed limit. So a better treatment of the outer rim alone
would still leave a leading-order cost inside the slabs.

**Open.** Can the leading constant for the best solid-disk Share
deficit be determined? And can a walk that follows a varying target
retain the grid-scale rate while connecting its occupied pieces?
