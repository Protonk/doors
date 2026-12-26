# Can the best walk drive the error to zero?

**Yes, in RMS.** Fix the cut due east and the target g from the
[approximation experiment](APPROXIMATION.md), the unit-peak Mitchell error.
Write

```text
E(n) = min over valid n-room runs of ( ∫₀¹ |f(x) − g(x)|² dx )^(1/2).
```

Here f is occupied thickness about the walk's own smallest enclosing
circle. For RMS the open-sector profile suffices because individual
[wall rays](STRIP.md#when-a-ray-follows-a-wall) have measure zero.
There is no rotation, vertical shift or fitted gain. For all
sufficiently large n,

```text
(1 / (√3 · 32^(3/2))) n^(−3/4)  ≤  E(n)  ≤  C n^(−1/8).
```

The exponents are bounds. The optimal rate remains open. The upper bound
comes from one explicit family of walks. More generally, for each continuous
periodic g with values in [0,1] and each ε > 0, there is an N(g, ε) such
that every n ≥ N(g, ε) admits an n-room walk fₙ with RMS error below ε.

The [second construction](UNIFORM.md) also controls the worst angular
error and improves the proved Mitchell RMS upper bound to O(n^(−1/4)).
At a given length the first walk can still have lower RMS. At 50,000 rooms
the respective errors against 1,024 target chords are 0.1762 and 0.1805.

For the constant target g = 1, the [paired-row construction](SOLID.md)
settles the optimal RMS and worst-ray rates at Θ(n^(−1/2)). Its proof
uses the freedom to fill the entire interior of the disk.

## See the construction

```sh
python3 -m python.examples.convergence
python3 -m python.examples.convergence --rooms 10000 50000 200000
```

Open `out/run-convergence.svg` and `out/run-fixed.svg`. The top row draws the rooms
and the target boundary. Below it, each purple value averages the thickness
in one of 1,024 angular intervals. The SVG stores each complete door string
in a `metadata` element. The first command lets the geometry determine the
length. The second prescribes three lengths.

| Slab height | Rooms | RMS against 1,024 target chords |
|---:|---:|---:|
| 7 | 4,872 | 0.270763 |
| 11 | 30,448 | 0.154849 |
| 21 | 407,924 | 0.069445 |

These are examples, not exhaustive minima. The scorer integrates the
squared error within each interval using the actual wall changes, before
averaging for the plot. The interpolation error of the target is at most
0.0000021 by the second derivative bound in the approximation notes.
The proof below uses the continuous target directly.

## Why the grid imposes an error at finite length

Let R be the enclosing radius in room units. If Share is below 1/4, RMS
is at least 1/4 by the difference in means. The normalized concave arch
has mean at least 1/2 by comparison with the tent joining its endpoints
to its peak. Otherwise R ≤ 2√(n/π).

Look just above and below the due-east ray. On at least one side of the
center, the next horizontal grid line is at least half a unit away.
If the center lies on a line, use the next distinct line. Set

```text
h = 1 / (32√n)    in turns.
```

Throughout that one-sided wedge the vertical excursion is at most
2πRh ≤ √π/8 < 1/2. So rays stay in a single row. Every radial endpoint
other than the center is on a vertical wall. Consequently the profile
there is exactly A sec²(2πt) for some constant A, where t is distance in
turns from the cut. This includes A = 0.

Let G(t) be g(t) or g(1−t) according to the side. Write q(t) = G(t) cos²(2πt).
On [0,1/32], q′ ≥ 2. To check this, use

```text
g(x) = (log₂(1+x) − x) / P,    P = max(log₂(1+x) − x) ≈ 0.08607133.
```

Substitution in g′ gives 2.9 ≤ G′ ≤ 6 on either side, so G ≤ 6/32.
Also cos²(2πt) ≥ 0.95 and 2π sin(4πt) ≤ 2.5. The product rule gives
q′ ≥ 2.9 · 0.95 − 2.5 · 6/32 > 2. The same slope bounds hold almost
everywhere for the 128-chord target because 1/32 is a knot on both ends.

Multiplying the residual by cos² can only reduce its magnitude. Even the
best constant fit to q incurs squared error

```text
min_A ∫₀ʰ (q(t) − A)² dt
  = (1 / (2h)) ∫₀ʰ ∫₀ʰ (q(t) − q(s))² ds dt
  ≥ (1 / (2h)) ∫₀ʰ ∫₀ʰ 4(t − s)² ds dt
  = h³ / 3.
```

Taking the square root proves the lower bound, including for small n.

## Why the obstruction shrinks away

### 1. Turn a desired profile into a region

Use a unit disk. On ray x fill from the center to radius √g(x). Call
this region T. Its squared radial thickness is g and its area is πμ,
where μ is the mean of g.

For any candidate walk, normalize its own enclosing disk to the unit disk
and let U be its room union. On each ray the absolute thickness difference
is at most the thickness of the symmetric difference. Since both profiles
lie in [0,1], the strip area identity gives

```text
∫₀¹ |f − g|² dx  ≤  ∫₀¹ |f − g| dx  ≤  area(U △ T) / π.
```

Thus we only have to approximate a region in area, even if some individual
rays remain very wrong.

### 2. Make one turning walk with switchable blocks

[weave.py](../python/doors_core/weave.py) uses an odd height b ≥ 7. Store each room center
(x + 1/2, y) as the integer pair (x, y). The prescribed center of the
disk is the origin in physical coordinates.

A block occupies four columns of one b-row slab. Start one row above
the bottom, entering from below. Zigzag up the first two columns for
an odd number H of rows. Cross the middle two columns one row higher.
Zigzag down the other pair for H rows and leave downward. Every step
alternates horizontal and vertical. The endpoint is independent of H.
Use H = 1 for a short block and H = b−2 for a tall one.

Between blocks, take two rooms on the slab's bottom row. At the end of
a slab step down and out, zigzag up two unused columns, and turn back
into the next slab. The transfer uses 2b+2 rooms. Odd b puts the last
horizontal step on the correct side for entry from below. Reflect
alternate slabs left-to-right. Path pieces are disjoint because the
interior connecting pairs use separate bottom-row columns and the
transfers lie outside both adjacent bodies except at their two reserved
bottom-row endpoints. The first entrance and final downward exit are free.
Translation sends room 1 to (0,0) without changing orientation.

### 3. Fix the smallest enclosing circle regardless of the switches

Put W = b² + 3, a multiple of four. Use slabs j = 1−b through b−2,
with bottom room centers at y = jb. The transfer from j to j+1 is on
the right for even j and the left for odd j. Let its body's reach be

```text
Tⱼ = W                                           for j = −1, 0
Tⱼ = 4 floor(√(W² − ((|j+1|+1)b + 1)²) / 4)    otherwise.
```

Use the same formula for the two ends with no transfer. A slab runs
from reach Tⱼ₋₁ on the entering side to Tⱼ on the leaving side. Its
width is a multiple of four. All reaches are at least 2b−2.

For an ordinary reach, the height term inside the root bounds |y| over
both adjacent slabs, including corners. Even adding two columns to the
reach keeps every corner within radius W+2. For a central reach the body
satisfies |x| ≤ W and |y| ≤ 2b+1/2. The first transfer column satisfies
|x| ≤ W+1 and |y| ≤ b+1/2. Both bounds fit inside

```text
R² = (W+2)² + (b−1/2)².
```

The outer transfer column skips the first and last rows, so |y| ≤ b−1/2.
The two central transfers attain opposite corners
±(W+2, b−1/2). They force the claimed center and radius.

### 4. Control area

The slab bodies tile a region inside the disk. They cover the concentric
disk of radius W−5b. Indeed the slab range covers those heights. At a
point (x,y) in a slab, either ordinary reach uses a height at most
|y|+3b. Increasing |x| by 4 and |y| by 3b keeps a point of radius W−5b
inside radius W by the triangle inequality. This allows for rounding
the reach down by less than four. The two central reaches already extend
to W. Thus only O(b³) area can be missed in the outer annulus.

There are M = Θ(b³) blocks since each has area 4b and the disk has
area Θ(b⁴). Make a block tall if its center lies in the scaled target,
short otherwise. Compared with painting entire selected blocks, each
block costs at most a constant number of missing or extra rooms.
Transfers add O(b²) rooms overall. After division by R² this changes
area by O(1/b).

A misclassified point in a block lies within one block diameter of the
target boundary, a normalized distance O(1/b). For the Mitchell arch,
the polar curve r = √g has bounded length. Its radius rises from 0 to
1 and falls to 0, so its length is at most 2 + 2π by radial and angular
variation. A curve of length L can be covered by O(1 + L/δ) disks of
radius δ by cutting it into arcs of length at most δ. Doubling the radii
covers its δ-neighborhood. Hence this last area error is also O(1/b).

For a general continuous periodic g the boundary still has zero area,
since it meets almost every ray in at most one positive radius. Its
shrinking neighborhoods have area tending to zero, which suffices for
convergence without a rate.

### 5. Hit every sufficiently large n

There are S = 2b−2 slabs. Counting the blocks and connectors gives

```text
Nlow  = 8M + 2b(S−1) − 2
Nhigh = Nlow + 4(b−3)M = πR² + O(b³).
```

The second estimate follows by painting every block tall in step 4.
Raising one block adds exactly d = 4(b−3) rooms.

For fixed μ > 0, choose an odd b with n between Nlow and Nhigh minimizing
|n − μπR²|. Such a b has b = Θ(n^(1/4)) and mismatch O(b³).
To see existence, put z = (n/(μπ))^(1/4). For μ < 1, the nearest odd
integer to z works for all large n since Nlow = O(b³) and
Nhigh = πb⁴ + O(b³). For μ = 1 round up after adding a sufficiently
large fixed constant to z to absorb the O(b³) deficit. These choices
give the stated mismatch, so the minimizer does at least as well.

Select exactly ceil((n−Nlow)/d) tall blocks, taking the largest values
of g(x) − r² at normalized block centers first. This selection is nested
with the initial center test. For Mitchell the initial length was within
O(b³) of n by step 4, so the changed blocks cost O(b³) area in total.
For the general continuous case the change costs o(b⁴).

Trim fewer than d final rooms. The last slab alone has at least b−1
blocks, hence at least 8(b−1)−2 rooms, so both central transfers remain
intact. The next discarded room is a legal exit. For μ = 0 the continuous
target vanishes everywhere. A two-column zigzag truncated at length n
has diameter growing linearly, so its Share and squared error tend to zero.

The normalized symmetric difference for Mitchell is therefore O(1/b).
Taking the square root and using b = Θ(n^(1/4)) proves the upper bound.

## A distinction the plot can hide

For the untrimmed walks, the ray due east runs through the connector row
at y = 0. In each group of four columns it sees two occupied squares
apart from endpoint effects. Weighting by squared radius still gives a
limit of 1/2 because the pattern repeats at bounded spacing. The target
there is zero. This also affects a shrinking open wedge, so the essential
supremum error of this construction stays large.

**Can a different walk drive the worst angular error to zero?** Yes.
The [uniform convergence proof](UNIFORM.md) moves the middle join away
from the center to limit how far any ray can follow the connectors.
