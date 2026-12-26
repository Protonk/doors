# Cantor the appraiser

A reader can have **every exact disk from both ends** and still be
missing one independent bit for every four rooms after a fixed startup
cost. Excuse Cantor from including his first room and the reader can
recover the entire message from one direction. Each bit is legible
for three visits. Then the disks agree again.

![The same 70 rooms above two rows of measured heights. The first row is constant. The second spells out 101100100101.](figures/cantor.svg)

Open [the interactive experiment](figures/cantor.html) locally. Start at
visit 13 and switch **Forget the first room** on and off. Try visits 12
through 16, then the same visits backwards. The controls also change the
longer message. The hallway and the counter instrument below them are
separate experiments. GitHub displays the HTML source. For a single
file to open in a browser, run the first command below.

```sh
python3 -m python.examples.cantor --html
python3 -m python.examples.cantor --message 000
python3 -m python.examples.cantor --message 1001101 --html out/run-custom.html
python3 -m python.examples.cantor --check
python3 -m unittest python.tests.test_cantor
```

[The calculations](../python/doors_core/cantor.py) use Python's standard library.
[The command line](../python/examples/cantor.py) also regenerates the checked-in SVG and
browser data with `--figures`. The browser switches between exact answers
computed in Python. Only drawing coordinates and chart values use floats.
The [measurement notes](SENSING.md) cover the 24 counters, a two-report
construction on a longer walk, and two results about this very strip.

* [One active detour among 64](SENSING.md#stronger-obstruction-on-this-strip-even-for-one-active-bit)
  takes exactly 17 adaptive disk queries in the worst case when zero
  active detours is also possible. Each query may select any subset
  of visits.
* [Moving a sample one visit later](SENSING.md#moving-a-sample-by-one-visit-can-beat-adding-an-observer)
  gives a uniform tolerance to changes in room dimensions. An extra
  observer taking the original samples from the opposite end cannot
  guarantee this.

## Who knows what?

* The **walker** enters from (0,−1), faces north at (0,0), turns at each
  room, and uses the last turn to exit. Both gates
  participate in collision checks. We identify walks with the same ordered
  rooms when only the choice of exit differs.
* **Cantor** sees the path. On arrival k he reports the unique Euclidean
  minimum enclosing disk Dₖ = (cₖ, Rₖ²) of the closed unit squares then
  owed. Neither gate is a room. For a fixed omission set S, use all
  visits i ≤ k with i outside S. An empty obligation gives a distinguished
  empty report. Keep the original visit numbers. Computation, memory,
  precision and delivery are free until a communication model is specified.
* The **reader** knows the rules, the frame, the policy, the report
  times and any stated family promise. The reader sees the reports,
  never the list of squares or the forcing corners unless expressly
  granted. The drawings show all three perspectives for comparison.

Call this transcript H_S. For a second pass, reverse the list of rooms
in the **same physical frame**, and count visits anew. The old exit is
the new entrance. [Reversal](REVERSAL.md) proves the registration rule,
the compulsory-turn conservation law, and the distinction between
being right, staying right and knowing. Here the reader faces a different
inverse problem. Knowing a numerical answer is permanent can leave the
path that produced it completely ambiguous.

The [existing exact disk routine](../python/doors_core/walk.py) uses square
corners. We can discard all but the leftmost and rightmost retained
square on each horizontal line of centers, then do the same vertically.
Every intermediate square lies in the convex hull of the two ends. This is just a shortcut for computing a
report. The obligation still covers every retained square. The tests
also compare against the original unabridged prefix histories.

## What a reversal can cost

Let A be the sum of the taxicab lengths of successive center movements,
d the taxicab distance from first center to last, and B = A − d.
If a coordinate travels P units positively and M negatively, its
contribution to B is P + M − |P − M| = 2 min(P,M). Thus B charges both
halves of the canceled movement. It vanishes exactly for coordinatewise
monotone trajectories. All three quantities are rational here.

For `RLRLLRRLLRRLLRRL`, exact arithmetic gives

| Direction | d | A | B |
|---|---:|---:|---:|
| Forward | 9/2 | 15/2 | 3 |
| Reverse | 9/2 | 9/2 | 0 |

**Hallway theorem.** Start with (0,0),(1,0). For j = 1,…,N put
aⱼ = 2 − 2bⱼ and visit x = 1,aⱼ at height 2j−1 and x = aⱼ,1 at
height 2j. Finish with x = 1,2 at height 2N+1 and exit north. Each
row is new, and vertical steps alternate with horizontal steps. The
4N+4 rooms have fixed endpoints and a common final disk with center
(1,N+½) and squared radius [9+(2N+2)²]/4. In either direction d = N+3/2.

**Proof.** After completing the bottom row the center is (½,0).
On a new top row y the center height is always y/2. Its x coordinate
is 1 if the current row already includes x = 2, otherwise ½.
For the first case the bounding rectangle has opposite occupied corners
at bottom left and top right. In the second case use the two-column
rectangle. The top has at least one square with an opposite bottom
corner. For an earlier square at x = 2 the farthest horizontal
distance from the center goes from 1 to 2, a cost of **three** squared
units. That square lies at least one row in from both vertical extremes,
saving at least y squared units vertically. If row 1 reaches x = 2,
row 2 starts there, so the first narrow top above such a square has
y ≥ 3. This proves containment and the forcing diameters at every step.

After the initial move to ½, each block with aⱼ = 2 takes the center
to 1 and back to ½ on entering the following odd row. The last row
then finishes at 1. Vertical travel is monotone. Rotation through
(x,y) ↦ (2−x, 2N+1−y) turns the reverse into another hallway with
reversed, complemented bits. Therefore

```text
B(forward) = N − number of ones      B(reverse) = number of ones
B(forward) + B(reverse) = N          B(forward) − B(reverse) = N − 2‖b‖₀.
```

The gap can be (n−4)/4 with both gates fixed across the family.
The interior cancellation for compulsory turns places no analogous
bound on this travel. This construction gives a linear lower bound.
It does not establish a general maximum over all walks.

## A first missing bit

```text
upper    RLLRRLRRLRLLRRLLRLRRLRRLLR
lower    RLLRRLRRLRLRLLRLRLRRLRRLLR
```

The two paths differ only at rooms 13 and 14, at x = 4 and 5, with
y = 2 or 0. Both complete 26-report histories agree in each direction.
At visit 13 the following corner pairs are diameters. Room numbers
are those of the walker, including any omitted visit.

| Obligation | Route | Center | R² | Opposite corners and their rooms |
|---|---|---|---:|---|
| 1–13 | Upper | (2,1) | 17/2 | (−½,−½) in 1 and (9/2,5/2) in 13 |
| 1–13 | Lower | (2,1) | 17/2 | (−½,5/2) in 5 and (9/2,−½) in 13 |
| 2–13 | Upper | (2,3/2) | 29/4 | (−½,½) in 4 and (9/2,5/2) in 13 |
| 2–13 | Lower | (2,1) | 17/2 | (−½,5/2) in 5 and (9/2,−½) in 13 |

In the third row, rooms 5 and 12 also give a diameter. Cantor can
already have the upper answer at visit 12. Room 1 supplied the low
left corner that previously balanced the high right one. Removing it
leaves the lower route's forcing pair intact. The proof of containment
below explains why nothing else takes its place on the upper route.

### Minimality by a small exhaustive lemma

At the first differing room, both walks have the same earlier rooms.
Call the two prospective positions a fork. For a lower bound, allow
both gates to disappear and impose no future viability test. Fix the
first step east by a grid rotation. At each subsequent step branch
perpendicularly, refusing only previously occupied rooms. At visit k
test every prefix of k−1 rooms with two free destinations. Recompute
both disks from all corners and compare **centers alone**.

| k | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Free forks | 1 | 2 | 2 | 4 | 6 | 10 | 16 | 26 | 42 | 68 | 106 |
| Equal centers | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |

These are **exhaustive finite results** from `forks`, reproduced by
`--check`. At step 1 the center is the room. At step 2 it is the
midpoint of the first two rooms, hence determines the second room.
The relaxation handles even different choices of entrance in reverse.

Consequently a pair with equal center histories both ways agrees on its
first 12 and last 12 rooms, or throughout if shorter. At the first
fork the destinations differ by two along one axis. The next step is
on the other axis in both walks, so the next rooms still differ.
At least two middle rooms are needed. **26 is minimal**, even with
only centers, by the finite lemma and the displayed valid pair.
For one direction, truncating the pair after room 13 and using the next
step as exit attains the bound of 13.

## A message of arbitrary length

Write Q for the following twelve centers, in order.

```text
(0,0) (1,0) (1,1) (0,1) (0,2) (1,2)
(1,3) (2,3) (2,2) (3,2) (3,1) (4,1)
```

For j = 0,…,N−1, t = 4+2j, append

```text
(t,2bⱼ)   (t+1,2bⱼ)   (t+1,1)   (t+2,1).
```

Put m = 4+2N and X = m+3. Append Q in reverse order with x replaced
by X−x, skipping the first two reflected rooms already present.
Exit at (X,−1). In each new two-column block the off-axis squares
are fresh and the walker advances two columns along y = 1. The left
end meets the first block only at its starting square. The reflected
tail starts its new visits at (m,2), beyond all variable columns.
The steps alternate axes, including both joins and both gates.
There are 12+4N+10 = **4N+22** rooms. Reflection across x = X/2
takes the reversed list to the construction for the reversed bits.

### Disk proof for every visit

A useful test for a proposed disk centered at (u,v) is the squared
distance of the farthest corner of the room at (x,y),

```text
(|x−u| + ½)² + (|y−v| + ½)².
```

When u = h/2 and occupied columns run from 0 to h, the horizontal
allowance is (h+1)²/4. A room at least one column inside each end
saves at least h units of that allowance. In the tables below write
D(h,v,H) for the disk with center (h/2,v) and R² = [(h+1)²+H²]/4.
A corner pair attaining opposite ends of the indicated width and
height forces this disk once containment is checked.

**Through Q** there is no message. For each block let k = 13+4j.
The first three relevant visits give the following disks.

| Visit | h | All rooms, either bit | Omit 1, lower | Omit 1, upper |
|---|---:|---|---|---|
| k | t | D(h,1,3) | D(h,1,3) | D(h,3/2,2) |
| k+1 | t+1 | D(h,1,3) | D(h,1,3) | D(h,3/2,2) |
| k+2 | t+1 | D(h,1,3) | D(h,1,3) | D(h,3/2,2) |

At either rightmost variable square, use the same left corners as at
visit 13. With all rooms, or with a lower detour, only the y = 3
rooms exceed the vertical allowance of D(h,1,3). They are interior
and need 4 extra squared units, available since h ≥ 4. In the upper
omit-first case the leftmost rooms have heights 1 and 2. Any y = 0
or y = 3 square is interior and needs just 3 extra units. The return
to y = 1 fits each disk. These inequalities include all earlier bits.

**The join at k+3.** Now h = t+2 ≥ 6. With room 1 omitted the disk
is D(h,3/2,2), forced by room 5 and the newest room. The same slack
argument applies. With all rooms its center and squared radius are

```text
u = h/2 − 1/(h+1),   v = 1,   R² = (u+½)² + 9/4.
```

The two left corners (−½,−½), (−½,5/2) and two right corners
(h+½,½), (h+½,3/2) are equidistant. Their convex hull contains
the center, so they force the disk by the
[corner certificate argument](REVERSAL.md#which-rooms-force-the-answer).
For interior columns the greatest horizontal distance occurs at one
of the two ends of the interior range. One step in from the left saves
2u > 4 against the left allowance. One step in from the right saves
2(h−u) > 6 against the right allowance. Even y = 3 fits in both cases.

**The ten remaining visits.** Read the rows of this table in order.
Repeated entries within a row keep the displayed disk.

| New rooms | h | All rooms | Omit 1 |
|---|---:|---|---|
| (m,2) | m | D(h,1,3) | D(h,3/2,2) |
| (m+1,2) | m+1 | D(h,1,3) | D(h,3/2,2) |
| (m+1,3) | m+1 | D(h,3/2,4) | D(h,2,3) |
| (m+2,3), (m+2,2) | m+2 | D(h,3/2,4) | D(h,2,3) |
| (X,2), (X,1), (X−1,1), (X−1,0) | X | D(h,1,3) | D(h,3/2,2) |
| (X,0) | X | D(h,1,3) | D(h,1,3) |

Use the lowest available left corner and highest right corner for
each new span, switching to the high left and low right corners for
the final omitted case. The extreme columns fit the stated vertical
intervals. Interior columns need at most 4 extra squared units and
have at least m ≥ 6. This proves the table, including the point at
which even the modified final disks agree with the full ones.

It follows that **every full report, in each direction, is independent
of every bit**. This includes the squared radii. The two directions
need not report the same coordinates as each other. With room 1
excluded, write Y for the reported center height. For r = 0,1,2,

```text
bⱼ = 2(Y₁₃₊₄ⱼ₊ᵣ − 1).
```

All other reports are independent of b. The reverse observer omits his
own first room and reads the reversed string. These are redundant
observations of the same message.

### Infinite walks

Continue the blocks forever without a right end. Every finite segment
is legal and has a next step available as an exit if truncated. Give
messages and walks the prefix topology. The encoding is continuous
because finite prefixes use finitely many bits, and the locations
at visits 13+4j recover those bits continuously. Its image is a copy
of Cantor space. Every finite full report is covered by Q or the
block proof. Thus the entire forward transcript map is constant there.

On omitting room 1 the history map is continuous in the product topology
on reports, and its inverse on its image is continuous. Reading m bits
requires only the first 13+4(m−1) reports. A threshold at 5/4 separates
the two heights, so ordinary real coordinates work too. There is no
limiting disk or traversal from infinity in this assertion.

## How much must Cantor forget?

Fix a family W of ordered room lists. Let f(W) be the minimum size
of a common fixed omission set making H_S injective, or infinity if
there is none. Different lengths are already visible. Deleting an
entry from a completed transcript can never split an equality class.
Deleting a room from the *input* can change arbitrarily late answers.
A sliding window is yet another policy, as a visit can matter now
and drop out later.

### An exact singleton test

For each pair of different paths form the set of indices i for which
the two histories after omitting i differ. One fixed omission works
exactly when these sets have a common member. Test all pairs, including
those originally distinguished. If H_empty was already injective,
f = 0. Otherwise a nonempty intersection means f = 1.

There is a geometric shortcut. For each prefix intersect the room sets
of **all** minimal corner certificates. An index outside the intersection
can be removed without changing this disk, since some certificate
survives. Conversely if removing i leaves the same disk, the remaining
rooms supply a certificate avoiding i. Thus in a pair originally tied
one only needs to try indices indispensable at some visit on at least
one side. Recompute at those affected prefixes to test whether the
new disks still tie. A common critical room can move both equally.
The shortcut also works with the empty-report convention at visit 1.

### Exactly two useful singletons on the message family

For every N ≥ 1, **f = 1, and the only working indices are 1 and 5**.
The first decoder was proved above. Omit 5 instead and sample one
visit later at 14+4j. Put h = 5+2j. The new heights are

```text
upper     1
lower     max(½, (12−h)/8).
```

The upper diameter using room 1 survives. For the lower route, when
h = 5 or 7, use the triangle with base from (−½,−½) to (h+½,−½)
and apex (½,7/2). Equidistance gives the displayed height at x = h/2,
strictly inside this triangle. For h ≥ 9 the diameter from (−½,3/2)
to (h+½,−½) gives height ½. In all cases the two extreme columns fit.
At height v of the proposed center, the y = 3 squares cost 12−8v
more vertically than the base, at most the horizontal saving h. The
other interior squares cost less. In particular the first gap is
only 1/8. This reader can tell the bits apart with less noise margin.

For necessity compare messages differing **only in their last bit**.
Let k be its first visit, t its column and m = t+2. Keep rooms 1
and 5. At k and k+1 the original diameters survive unless the new
room itself is omitted, in which case the previous report simply
persists. At k+2 the k+1 diameter still works unless k+1 was omitted.
In that case the join calculation applies with h = t+1. For h = 5
the y = 3 rooms lie on the left half, saving at least 2u > 4,
and all other interior rooms need at most two extra units against
the right allowance. At k+3 the usual join applies or this visit
itself is omitted.

For the remaining visits, if (m,1) was omitted, the displayed tail
diameters survive. Otherwise the retained common rooms include
(0,0), (0,2) and (m,1). Their presence makes both variable columns
irrelevant even if a later tail room is missing. To see this, take
the disk of just the common retained rooms. Its center height v lies
in [0,3], since moving an outside height to the nearest endpoint
reduces every farthest-corner distance. For either variable height
take a left outside corner of that height and a right outside corner
of (m,1) on the farther vertical side. Interpolate their squared
horizontal distances to the x coordinate of a variable corner.
The actual horizontal square is smaller than the interpolant by
z(m+1−z), where z is distance from the outer left edge. Here
1 ≤ z ≤ m, so the saving is at least m ≥ 6. The vertical square
needs at most 6 more than at the right and no extra against the
left. Thus all variable corners fit. The pair remains tied.

This also shows that a singleton working uniformly in length need
not be unique. For the infinite message, the same two decoders work.
The assertion of uniqueness above concerns the finite families.

### Fixed omissions can trade one distinction for another

Compare the upper and lower walks truncated at 13, using the next
step to exit. Omitting 1 separates them. Now prepend a room, mapping
each old center (x,y) to (y+1,x) and starting at the origin. The new
words are `RLRRLLRLLRLRLR` and `RLRRLLRLLRLRRL`. With all rooms
their final centers are (5/3,5/3) and (34/21,40/21). Omission 1
restores the original tied pair in a different frame. This is why
the singleton test must also examine previously separated pairs.

### A sharp short-window result

A window of any fixed width **1 through 12** gives an injective
history on *all* valid ordered paths of all lengths. Consider the
first differing visit. Width 1 reports that room, width 2 determines
it from the previous room and the midpoint. For larger windows the
common retained prefix before that arrival and the two possible
destinations make a fork of length at most 12, ruled out by the
finite lemma. The same argument handles the initial short windows.
Every width ≥ 13 fails as a universal rule, by the two 13-room paths.
Windowing can lose a past disk. Neither radius monotonicity nor the
permanence rule for cumulative histories should be assumed for it.

For the family of **all** n-room paths the finite lemma gives f = 0
through 12 and f = 1 at 13. Starting at room 2 works there because
room 1 is known. At 14, **f = 2**. Starting at room 3 works because
its position (±1,±1) determines the horizontal first step and then
the vertical second step. Apply the lemma to the remaining 12 rooms.
For the lower bound these two equal-history pairs have disjoint
singleton options, by exact enumeration of their 14 possible deletions.

| Pair | Successful singleton indices |
|---|---|
| First 14 visits of the displayed upper and lower walks | 1, 5 |
| `RLLRLRLLRLLRLL` and `RLLRLRLLRLLRRL` | 2, 10 |

A delayed start omits an initial interval. It can be strictly weaker
than an arbitrary singleton. Here is a finite example with four
15-room paths.

```text
RLLRLRLRRLRRLLR   RLLRLRLRRLRRLRL
RLLRRLLRRLLRRLL   LRRLRLLRRLLRRLL
```

The first pair ties with delays 0, 1 and 2. Any longer delay merges
the second pair, whose only different rooms are 2 and 3. Omitting
just visit 11 separates all four, checked with exact disks.

### Five paths with f = infinity

Use `obstruction()` for the five valid 37-room words. Three are thin
vertical strips. Start at (0,0) and for j = 0,…,8, y = 2j append

```text
(sⱼ,y)   (sⱼ,y+1)   (0,y+1)   (0,y+2).
```

Exit east. Use all signs +1, then change only sign 0 or only sign 6.
To distinguish the first path from each variant any fixed policy must
retain at least one of {2,3} and at least one of {26,27}.

The other two paths take the first 36 rooms of the
[interior construction](REVERSAL.md) `interior_tail(1)`, then
visit either (6,8) or (6,10) and exit west. Their common prefix
has R² = 85. The mandatory choices above keep one of (1,0),(1,1)
and one of (11,12),(11,13). Let p be the midpoint of the retained
pair, and r² the squared radius of its two-square disk. In all four
cases r² ≥ 66 and every possible final corner z has |z−p|² ≤ 22.
These bounds are checked directly in the tests.

Let c,R be the center and radius of the retained common prefix.
Averaging squared distances to the pair's two opposite corners gives

```text
66 + |c−p|² ≤ r² + |c−p|² ≤ R² ≤ 85.
```

Hence |c−p|² ≤ 19. Each final corner has

```text
|z−c|² ≤ |c−p|² + 22 + 2√(19·22) < |c−p|² + 66 ≤ R².
```

Keeping the last square cannot change the disk. Omitting it cannot
separate the pair either. This proves impossibility with distinct
room lists and a known common length.

**Adaptive repair.** The reader can prescribe a public rule using
only earlier reports. Keep the first four visits. If the fourth
center's x coordinate is 1, omit visits 5–36. Otherwise retain
everything. The two long paths trigger the omission and finish with
centers (3,4) and (3,5). The strips give x = ±½ at visit 4 and
their ordinary histories distinguish them at visits 2 or 26.
No path-dependent policy choices are privately transmitted.
A short sliding window also distinguishes all five.

**Open.** At what first length does the family of all paths have
infinite f? These examples place the first such length between 15
and 37 inclusive. They establish no monotonicity in length.
