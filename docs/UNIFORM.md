# Can one walk control every ray?

**Yes.** For every continuous periodic g with values in [0,1] and every
ε > 0, there is an N(g, ε) such that for each n ≥ N(g, ε) some valid
n-room run has thickness fₙ satisfying

    sup over all turns x of |fₙ(x) − g(x)| < ε.

Here fₙ measures the union of closed rooms on each ray, including
[rays along walls](STRIP.md#when-a-ray-follows-a-wall). The cut stays due east.

The dependence on g matters. Fix a length limit first. There are only
finitely many walks up to that limit. Give each a different angle and set
the target there to whichever of 0 and 1 differs more from that walk.
Join the values linearly around the circle. Every walk on the list now
misses this continuous target by at least ½ somewhere.

For the unit-peak Mitchell arch, write E∞(n) for the smallest worst-case
absolute error. The argument below gives

```text
1 / (32√n) ≤ E∞(n) ≤ C n^(−1/4)    for sufficiently large n.
```

This also improves the [RMS upper bound](LIMIT.md) for this target. The
optimal Mitchell rate is unknown. For the [solid target](SOLID.md)
the optimal rate is Θ(n^(−1/2)).

## What went wrong with the first walk?

The old connector row runs along a diameter. The ray due east sees about
half a row. A ray just above it can follow a nearly full row even where
the target is almost zero. At 50,000 rooms the largest error is 0.9350
near 0.500°, almost twice the error at 0°.

```sh
python3 -m python.examples.worst                   # compare at fixed slab heights
python3 -m python.examples.worst --rooms 50000     # write out/run-worst-50000.svg
python3 -m python.examples.worst --rooms 10000 50000 200000
```

| Rooms | Original worst error | New worst error | New worst direction |
|---:|---:|---:|---:|
| 10,000 | 0.9241 | 0.5445 | 104.226° |
| 50,000 | 0.9350 | 0.3678 | 99.328° |
| 200,000 | 0.9388 | 0.6114 | 2.818° |

These are examples from two constructions. The exact-length walk can
get worse before it gets better. The slab height changes in odd integer
steps, and matching a prescribed count changes which blocks are tall.
At 200,000 rooms the new profile has thickness 0.4185 due east. Without
the length adjustment it is zero there.

[worst.py](../python/doors_core/worst.py) checks both one-sided limits at sector boundaries.
On each arc it splits at extrema of the target and at stationary points
of A sec² θ + B csc² θ, where tan⁴ θ = B/A when both terms are present.
On a monotone piece each function lies between its endpoint values.
Pairing endpoints bounds the largest possible discrepancy. The search
bisects until the bound is within 0.000001 of a value already found in
that degree. These are floating-point estimates. A vertical ray can
coincide with a wall, so the program separately takes the union of the
two adjacent columns there. No horizontal wall contains the center in
this construction.

## Construction

Use [weave.py](../python/doors_core/weave.py) with `uniform=True`. Supply the target as a
function of turns and give its mean over one turn. The code trusts that
mean. An explicit `mean=1` in `at_length` declares the constant solid
target and uses [paired rows](SOLID.md), bypassing the slab planner.
Use `weave` directly for fixed-height slab experiments. The general
planner clips sampled values that stray outside [0,1] by at most 16
machine epsilons. Larger excursions and nonfinite values raise an error.

This example aims for two peaks, one due east and the other due west.

    >>> from math import cos, tau
    >>> from python.doors_core.weave import at_length, word
    >>> rooms, r2 = at_length(50000, lambda x: (1 + cos(2*tau*x))/2, mean=.5, uniform=True)
    >>> len(word(rooms))
    50000

Keep the four-column blocks, side transfers and disk of the
[original proof](LIMIT.md). Change two things.

1. Move the join at height zero up to s = 2 floor(b/4). The two adjoining
   slabs now have heights b+s and b−s. Both are odd, so all turns still
   work. The transfers still reach the opposite corners
   ±(W+2, b−1/2). The left transfer extends upward only to s, and the
   right one starts higher. Neither increases the largest absolute height
   of its outer column. The ordinary reaches still bound both slabs on
   their side. The same disk is therefore minimal.
2. Fill from the **rim inward**. In the normalized disk, set
   ρ(x) = √(1−g(x)). The annular interval ρ(x) ≤ r ≤ 1 has thickness
   1−ρ(x)² = g(x). Make a block tall when its center lies in this region.
   For a prescribed length, rank centers by r−ρ(x), largest first.

## A bound on every ray

All estimates below are uniform in direction. Normalize lengths by
R = Θ(b²). Write δ = O(1/b) for an upper bound on a normalized block
diameter. We compare the walk with the ideal region in three steps.

**Outer edge.** The slab bodies still cover the disk of radius W−5b in
grid units. The original reach argument applies because the moved join
changes the relevant height by at most b/2. In particular the height
used to choose either ordinary reach is at most |y|+3b for a point in
its slab. Transfers and the omitted fringe are in an outer annulus of
width O(b). Its normalized squared radial thickness is O(1/b) on every
ray.

**Connector rows.** Compare each tall block with a fully painted block
and each short one with an empty block. Away from the outer edge, all
differences are within three rows of a horizontal join. The joins are
separated by at least b/2, and the nearest one to the center is at
distance Θ(b). Let Y = R |sin θ| be a ray's vertical excursion. For
large b, either it misses all these bands or Y is at least a constant
times b. In the latter case it crosses O(1+Y/b) bands. Each has bounded
vertical width. The fraction of the ray they cover is therefore

```text
O((1 + Y/b) / Y) = O(1/b).
```

Squared radial thickness costs at most twice that fraction. This is the
step that fails when the join passes through the center.

**Painting whole blocks.** Allow any threshold t on the ranking score.
The corresponding ideal inner radius is h(x) = clip(ρ(x)+t, 0, 1).
All these h have the same modulus of continuity bound as ρ. Block centers
are strictly inside the disk and away from the origin, so clipping changes
no center decisions. Ties at the threshold may go either way.

For a point at radius r ≥ √δ, its block center differs in radius by at
most δ and in angle by O(δ/r). If the two classifications disagree,

```text
|r − h(x)| ≤ δ + ωρ(C δ/r),
```

where ωρ is the modulus of continuity of ρ in turns. Thus the discrepancy
on each ray is confined to the small disk r < √δ and a shrinking interval
around h(x). Its squared radial thickness tends to zero. The argument
also covers a ray exactly along a block edge by applying it to each
incident block.

For Mitchell, ρ is Lipschitz. At the unique maximum of g, 1−g vanishes
quadratically with positive second derivative, so the square root has
bounded one-sided slopes. Elsewhere this follows by differentiation,
including the one-sided derivatives at the cut. Consequently
|r−h| ≤ Cδ/r. Since r ≥ √δ, this also gives h ≤ (1+C)r, whence
|r²−h²| ≤ C′δ. The small disk costs at most δ. Together the three steps
give a uniform error O(1/b) against the threshold's ideal profile.

## Prescribing the room count

The short and tall capacities are still Θ(b³) and πR² + O(b³),
respectively. The total transfer length is unchanged. Raising one block
in a slab of height H adds 4(H−3) rooms. Stop at the first ranked prefix
with at least n rooms and trim the excess. This removes fewer than 6b
rooms. The last slab has at least 8(b−1)−2 rooms, so the trim stays in
the outer fringe and preserves both contacts. The first removed room is
an available exit. A threshold t as above describes this prefix before
trimming, even when several scores coincide.

For positive mean μ, choose the feasible b minimizing |n−μπR²| as in
[the length argument](LIMIT.md). Then b = Θ(n^(1/4)) and the actual
mean differs from μ by O(1/b). For μ = 0 choose the largest feasible b.
Then b = Θ(n^(1/3)) from the short capacity and Share is O(1/b).

It remains to rule out a persistent bias from the threshold. Every
ideal profile 1−h² lies **entirely above or entirely below** g. Its
mean tends to μ by the preceding error bounds. The absolute difference
therefore has integral tending to zero. The profiles are uniformly
equicontinuous, so a discrepancy of fixed height would persist over an
interval of fixed positive width. This proves uniform convergence.

For Mitchell the ideal mean differs from μ by O(1/b). On a fixed arc
where ρ stays strictly between 0 and 1, small shifts change squared
radius by at least a constant times |t|. Larger shifts would give a
nonvanishing mean difference by monotonicity. Hence |t| = O(1/b) and
clipping bounds the uniform change by 2|t|. This proves the claimed
upper rate.

## Trying the neighboring heights

At 230,396 rooms the default rule picks b = 17. That is exactly the
capacity with every block tall. Mitchell, the constant μ equal to its
mean, and μ + ¼ sin(2πx) produce the very same walk. One room later
b = 17 is infeasible and the default switches to b = 19.

Try the default height and its feasible odd neighbors in a single table.

```sh
python3 -m python.examples.worst --neighbors --rooms 15250 200000 230396 230397
```

For each candidate, take the interval from the first excluded score
to the last included score. Use an unbounded end if all blocks are
included or all are excluded. The nearest point to zero in that
interval is the smallest change t in inner radius that permits the
chosen blocks, allowing ties at the threshold. The optional rule
minimizes |t|, preferring the default on ties. Use
`at_length(n, uniform=True, neighbors=True)` to build its walk.

| Rooms | Default b | Worst error | Smallest-shift b | Worst error |
|---:|---:|---:|---:|---:|
| 15,250 | 9 | 0.6533 | 11 | 0.7181 |
| 200,000 | 17 | 0.6114 | 19 | 0.3773 |
| 230,396 | 17 | 0.9566 | 19 | 0.3135 |
| 230,397 | 19 | 0.3135 | 19 | 0.3135 |

At 15,250 rooms the smaller shift makes the worst error larger. The
score accounts for the ideal boundary shift but ignores the placement
of individual blocks and connectors.

The convergence proof allows any of these choices. For μ > 0, changing
b by two changes πR² by O(b³), preserving the O(1/b) bound on the
mean discrepancy. For μ = 0 the neighboring feasible height is still
of order n^(1/3), so Share stays O(1/b). The remaining estimates apply
to each height separately.

## The remaining gap

Use the [one-sided wedge at the cut](LIMIT.md) of width h = 1/(32√n)
turns. If Share is below 1/4, the difference in means already suffices.
Otherwise multiplying f by cos² makes it constant on the wedge, and the
similarly weighted Mitchell target increases by at least 2h. No constant
can match both ends within less than h. Taking one-sided limits gives
the lower bound even if the cut itself lies on a wall.

Can the walk match the grid-scale lower rate n^(−1/2), or does the cost
of connecting many small blocks force a slower rate?

The all-tall weave already loses order n^(−1/4) in Share for a solid
disk. [Accounting for the missing area](SOLID.md#where-the-old-weave-loses-area)
separates the stepped boundary from the gaps inside the slabs. Both
contribute at leading order. Paired rows avoid both costs for the
constant target, but they do not yet handle a varying inner boundary.
