# Does a walk look different going out than going in?

Two walkers use the same passages in opposite directions. Each sees the
squares already visited and gets the exact smallest enclosing disk of the
rooms so far. Give both operations for free. What changes with direction?

| What we compare | Result |
|---|---|
| Number of compulsory turns | The difference is at most **two**, attained at every length from 11 on. |
| Number of disk revisions | A family of 4m + 3 rooms differs by **m**, with equal numbers of compulsory turns. |
| Distance traveled by the center | The same family differs by **m/√2** room widths. |
| Time when the disk becomes permanent | The largest gap at length n is **n − Θ(√n)**. |
| Time spent with the permanent disk before knowing it is permanent | Even knowing n, the largest delay is **n − Θ(√n)**. |

These are proved statements. The [small census](#finite-observations)
also suggests a more restrictive symmetry question about the *sequence*
of choices. It remains open here.

![Eleven rooms. Four compulsions going out and two coming back, with identical radius histories.](figures/reversal-11.svg)

The maps keep the rooms in the same places and renumber them in visit
order. A room's color describes its **outgoing** turn. The teal line
tracks the center. Red points give one set of corners that establishes
the final disk as early as possible in that direction. The staircase
shows squared radius on a common scale from zero to the final value.
Its dots mark revisions. The bottom row lights up whenever the center
is exactly right, even if the radius is still wrong.

## The Doors Dozen

Open [the player](figures/dozen.html) locally. Read the left pane from the
entrance and the right pane from the exit. The white dots meet at room
31. The gold trails join successive centers of the smallest enclosing
disks. Diamonds mark compulsory turns. Ticks above the scrubber mark
forward revisions and ticks below it mark reverse revisions.

Every walk enters from (0, −1), visits (0, 0) first and (0, 2) last, and
leaves through (−1, 2). Each covers 61 squares. The final disk has center
(0, 0) and squared radius 125/2. In both directions there are exactly 12
compulsions and 24 disk revisions. None of the twelve occupied shapes
can be made into another by translating, rotating or reflecting the grid.

**What the counts miss.** In *Kite*, the reverse disk settles at visit
37. The forward disk takes another 16 arrivals to catch up. In *Eclipse*
both settle at visit 45. Even there, the two schedules differ. Across the
twelve walks, all 24 sets of revision times are distinct.

Try **Centers only** on the first walk. The forward center is exactly
right on arrival 1, leaves on arrival 2 and returns at 53. The same
pattern holds throughout the dozen, with different return times. The
label “Set” is retrospective. It marks the last revision and makes no
claim about what a walker could know then.

**Selection.** I searched alternating grid paths with those fixed
endpoints, keeping the corners inside the target disk and looking for
opposite corners on the rim. I grouped candidates by compulsion and
revision counts in both directions, then picked varied silhouettes,
center trails and settling times. These are twelve witnesses. The
selection makes no claim about frequency or optimality.

**Playback.** Each walk lasts 12 seconds. Press Space to pause, use the
arrow keys to step by room, or press M to stop at the meeting. While
paused, choose another silhouette to keep the arrival number fixed.
Shift with an arrow changes walks. The repeat button loops one walk.
The information button shows the current door word. Only the white
walker interpolates between rooms. Disk reports change on arrival.
Rendering rounds the coordinates and the displayed squared radii.

**Rebuild and check.** The [Julia generator](../julia/dozen.jl) holds the
twelve words. It writes the data inside the standalone player, encoding
each report as four integers (a, b, c, d) for center (a/d, b/d) and
squared radius c/d. The [Python check](../tests/test_dozen.py) recomputes
all 1,464 reports and both kinds of event from the words alone. After
[setting up Julia](JULIA.md), run these commands from the repository root.

```sh
julia +1.13.5 --project=julia --startup-file=no julia/dozen.jl
julia +1.13.5 --project=julia --startup-file=no julia/dozen.jl --check
python3 -m unittest tests.test_dozen
```

## Reproduce the experiments

Use Python 3.8 or later from the repository root. No packages are needed.

```sh
python3 -m python.examples.reversal
python3 -m python.examples.reversal --doors LLR --history
python3 -m python.examples.reversal --doors LLRLLRLLRLR
python3 -m python.examples.reversal --through 12
python3 -m python.examples.reversal --through 21
python3 -m python.examples.reversal --symmetry 49
python3 -m unittest python.tests.test_reversal
```

The first command draws the four examples in this note. A supplied word
produces a single `out/run-*-reversal.svg`. The report uses `.` for choice
and `!` for compulsion. Add `--history` to see each room, decision,
center and squared radius in the same physical frame. Both the census
and the continuation search are intended for small examples. The number
of branches can grow exponentially.

[The implementation](../python/doors_core/reversal.py) uses the existing
[placement and exact circle routines](../python/doors_core/walk.py).
Center coordinates, squared radii, support tests and event times use
exact arithmetic. We use floating point for distances involving square
roots and for rendering.

## Reversal with both gates

Write the physical path as p₀, p₁, …, pₙ, pₙ₊₁. The reserved entrance
p₀ = (0,−1) and exit pₙ₊₁ count for collisions. Only p₁ through pₙ
contribute squares to the disk. At pᵢ the incoming and outgoing unit
vectors are perpendicular. Backwards they exchange places and both
change sign, so the turn exchanges L and R. Reading the turns in
reverse order gives exactly the proposed operation.

To register the normalized reverse path, put (a,b) = pₙ − pₙ₊₁ and use

```text
T(x,y) = pₙ + (b x + a y, −a x + b y).
```

This sends (0,0) to the last room, north to the reversed initial
heading, and (0,−1) to the old exit. It is a translation and a rotation
by a multiple of 90°. Induction on turns sends the whole reverse path
to pₙ₊₁, pₙ, …, p₀, including the new exit. Distinctness is preserved
in both directions. Reading backwards twice and exchanging twice
restores the word. **Reversal is an involution on valid strings.**

Length, pairwise distances between corresponding rooms, disk radius,
area and Share agree exactly. In their separate normalized frames the
positions and disk centers can differ, and the angular profiles can
have a phase shift. After registration the occupied region, passages
as undirected edges, final circle and thickness on every physical ray
are identical. The time order and the gate roles have changed.

## What pays for a compulsory turn?

On arrival the walker knows p₀ through pᵢ. It checks the two neighbors
perpendicular to its incoming direction. Two free means choice, one
means compulsion, zero means failure. A valid string always has at least
the destination it uses, including at room n. A step can be locally
available and lead to failure later. For example, the legal exit of
`LRLLRLLRLL` has no free turn if treated as another room.

| Room | LLR | LRR |
|---:|---|---|
| 1 | Choice | Choice |
| 2 | Choice | Choice |
| 3 | Compulsion | Choice |

In [the three-room drawing](figures/reversal-3.svg) the forward walker
at (−1,−1) cannot turn toward (0,−1), the entrance. Its other
destination (−2,−1) is free. The reverse walker at the old first room
can turn either north or south. The old entrance is now its available exit.

### Proof of the conservation law

A **contact** is an edge of the grid between two nonconsecutive path
squares pᵢ and pⱼ, i < j. Ignore a contact between the two gates.
A grid step changes checkerboard color, so j − i is odd. Each turn
switches axes. Consequently

```text
outgoing axis at j = incoming axis at i.
```

For interior rooms, call the contact active if it lies on this common
axis. At j in the forward direction it occupies one of the two
prospective destinations. The actual step must take the other. At i
in reverse, exactly the same edge blocks the turn toward j. A contact
on the perpendicular axis blocks neither. Every compulsory turn has
exactly one blocker. This pairs interior compulsions one for one, even
when the visits are far apart. In `LLRRLRRLRRLL`, contact (1,12)
is active and (2,11) is inactive.

For a gate use the axis at the room end. Let I count active interior
contacts, E those involving the original entrance, and X those involving
the original exit. Only an entrance is reserved in advance. Thus

```text
C(forward) = I + E       C(reverse) = I + X       Δ = E − X.
```

Every neighbor of the entrance has odd index if visited as a room.
Its outgoing axis is horizontal. Only the two squares (±1,−1) can
therefore contribute to E. Reversing gives the same bound for X.
Since both counts lie in [0,2], **sup |Δ| = 2** once we exhibit a witness.

For `LLRLLRLLRLR`, the active contacts are (0,3), (3,6), (6,9) and
(0,11). Both entrance neighbors contribute. The exit contributes
nothing. The forward compulsions occur at 3, 6, 9, 11 and the reverse
ones at 6, 9 in reverse numbering. The two squared-radius histories
are exactly the same. Append any prefix of `LRLR…` to continue up
and right from the old exit. The new exit has no active contact and
both entrance obstructions remain.

Eleven is minimal. The first visit to either blocking square can occur
no earlier than room 3. To reach the other takes equally many horizontal
and vertical steps, starting horizontally. Each count must be even by
the displacement (±2,0). Four steps would require stepping straight
onto the reserved entrance first. At least eight steps are needed.

### Timing can still accumulate

At a cut after room k, count only interior contacts. In the physical
rooms 1 through k, reverse compulsions minus forward compulsions equal
the number of active contacts with i ≤ k < j. A contact wholly on the
left pays once each way. A crossing pays only on its earlier end
in that part of the drawing.

For instance, concatenate `LLRR` repeated m times, `LRRL`, and `RRLL`
repeated m times. The first two-row band runs left, the second runs
right directly above it. The length is n = 8m + 4. At x = −2j, for
j = 0,…,m, rooms 4j + 1 and n − 4j lie at heights 0 and 1. These
vertical contacts are active and straddle the middle cut. The imbalance
on one side of the drawing grows linearly although it cancels globally.

There is a probabilistic reading if we specify a sampler. Choose
uniformly among *locally free* destinations and stop on failure.
A particular valid n-turn string has probability 2^(C−n), so the
forward to reverse probability ratio is 2^Δ, between ¼ and 4. Conditioning
on success at length n cancels the same normalizer. The repository's
ordinary rejection sampler instead flips a fair coin at every turn
and is uniform on valid words. Neither observation assigns a computational
cost to a decision.

## A disk revision always moves the center

Let Dₖ = (cₖ,Rₖ²) be the smallest disk containing the first k closed
unit rooms. Record it on arrival, before choosing door k. In reverse
use the same squares in reverse order. We count changes from room 2
onward, excluding initialization.

**Proof.** The smallest disk of a finite set of corners is unique.
Two different centers with the same optimal radius would give a smaller
radius at their midpoint by the squared-distance identity. Its center
lies in the convex hull of the corners on the rim. Otherwise moving
slightly toward that hull decreases all maximum distances while the
other corners still have slack. Conversely, if rim points have weighted
average c with nonnegative weights summing to one, their weighted mean
squared distance to another point z is R² + |z − c|². They alone force
the disk.

Adding a room can only increase or preserve the radius. If it stays
the same, uniqueness for the earlier rooms fixes the center. If the
radius grows but the center stays fixed, all old corners are strictly
inside. The new square alone would have to force the entire disk.
Its own smallest disk cannot contain a second distinct unit grid
square. Hence **center and radius change on exactly the same steps**.
The first occurrence of the final *disk* is permanent, even though a
correct center alone can be lost.

The same weighted identity on the old support gives

```text
|cₖ − cₖ₋₁|² ≤ Rₖ² − Rₖ₋₁².
```

The squared steps sum to at most Rₙ² − ½. For M revisions the actual
travel, the sum of ordinary Euclidean steps, is at most
√(M(Rₙ² − ½)) by Cauchy–Schwarz. Counting moves alone loses their sizes.

### Which rooms force the answer?

A planar convex hull containing the center has a segment or triangle
of its vertices containing the center, by triangulating the hull.
Thus a minimal corner certificate is an antipodal pair or a triple
whose triangle strictly contains the center. Boundary cases reduce to
a pair. A rim corner cannot belong to two distinct squares here. It
would lie between two other corners, impossible on a strictly convex
disk boundary. The code lists the rooms supplying each certificate.
For example, `LLRRLRRLLR` needs corners from rooms 1, 3 and 10.

Let S range over the room index sets of those certificates, all in
forward numbering. The first permanent times are exactly

```text
T(forward) = min_S max S
T(reverse) = n + 1 − max_S min S.
```

Once any certificate is present, the prefix has the final disk.
Conversely a prefix with that disk already contains a certificate.
Different directions may finish with different evidence. In `LRRL`
the two opposite pairs are {1,3} and {2,4}. Each walker finishes at
its third room.

## Equal compulsion counts, linearly different revisions

![Seven rooms. Both walkers are forced twice, but one disk changes five times and the other four.](figures/reversal-7.svg)

**Construction.** Take `LRL` followed by m copies of `LRRL`. This
gives n = 4m + 3, starting with `LRLLRRL` for m = 1. Draw the walk
with the first room at the upper left, reflecting the whole drawing
as needed. The union is a rectangle of height 2 and width 2m + 2
missing only its lower left square. The first column has one room.
The walk fills each later column vertically, going down the even
columns and up the odd ones. It exits beyond the last column.
Neither gate contributes an active contact. Forward compulsions
are at 5,7,…,4m+3 and reverse ones at 4,6,…,4m+2. Each count is 2m.

Use [0,j] × [0,2] as the bounding box through column j. Whenever the
bottom right corner is present, it and (0,2) force the rectangle's
disk with center (j/2,1). Entering an odd column reaches this disk
immediately, so its second room changes nothing. Entering an even
column reaches only its top square. Then (0,1) and (j,2) force the
disk with center (j/2,3/2) and squared diameter j² + 1. For even
j ≥ 4 the lower corners in earlier columns fit because
(j−2)² + 9 ≤ j² + 1. At j = 2 there are just two top squares.
Descending to the second room revises the disk again.

Backwards the first column encountered is full after two rooms.
From then on, each new column immediately supplies a corner opposite
one on that first column. Its second room, if any, leaves the disk fixed.
Adding up the center steps gives

| Quantity | Forward | Reverse |
|---|---:|---:|
| Compulsions | 2m | 2m |
| Revisions | 3m + 2 | 2m + 2 |
| Center travel | 1 + m(1 + 1/√2) | 1 + m |

In particular the revision gap is m and the travel gap is m/√2.
This proves linear discrepancies along the family. We have no optimal
upper constant for the revision gap.

## Being right, staying right, knowing

![A center correct at room 3, lost at room 4 and recovered at room 17.](figures/reversal-17.svg)

For `RRLRRLRRLRLRRLRLR`, the final center is (½,−½). At room 3
the forward center is already there, with R² = 2. At 4 it departs,
and it returns at 17 with R² = 10. Only rooms 7 and 17 supply the
diameter. Reversal reaches the permanent disk at room 11.

The appraiser in this experiment knows the rules and the observed
path, including the reserved entrance and current heading. It sees
the prefix disks and has no information about the future door letters.
Each appraiser works in its own starting frame. We register the two
histories afterward, so neither gets the other endpoint as a hint.
Room k means k−1 turns have been observed. In particular, a locally
available turn can still be incompatible with a given total length.

For known n, consider **every valid n-letter word beginning with the
observed prefix**, including the obligation to exit. Define P as the
first arrival at which every completion has the same final disk.
At P the appraiser can predict the answer, possibly before the
prefix disk displays it. The first time the appraiser can certify its
*current disk* is K = max(P,T). A later increase cannot be undone,
so agreement of every completion with the current disk also precludes
a temporary change of center on any completion.

| Event for the 17-room example | Forward | Reverse |
|---|---:|---:|
| First correct center | 3 | 11 |
| Last departure from that center | 4 | None |
| T, first permanent disk | 17 | 11 |
| P, final disk predictable with n given | 16 | 15 |
| K, current disk certified with n given | 17 | 15 |
| Current disk certified without n, before exit | Never | 17 |

For another distinction, `LRRL` and `LRLL` agree on arrival at room 3.
The actual `LRRL` disk is then final but `LRLL` can enlarge it. Even
knowing there will be four rooms, the appraiser cannot certify until
room 4. The eleven-room extremizer likewise reaches its disk at 7
and certifies at 11 in both directions.

**Unknown length.** Allow any legal turn to be the exit. At a viable
prefix, stopping now is possible. To refute certainty we need a
continuation that visits a room outside the current disk and still has
a legal exit. The first such viable escape suffices. If none exists
the search terminates anyway, since there are only finitely many
distinct grid squares inside the disk. A blocked room with no exit
does not count. The report prints `None` if the walk ends before
certainty is attained. An announcement of completion would of course
settle the question.

Try `python3 -m python.examples.reversal --doors LRRLRLRRLRLRRLRRLR --history`.
The forward disk is permanent at 12. At 16 there is still an alternative
via (2,−2), (3,−2), then a legal exit. At 17 the only available
destination is (1,0), inside the disk. From there either (1,−1) or
(1,1) can be the exit, but neither could itself be a room with a
free turn. This certifies the disk at 17 even without a length.

The census groups final disks by shared prefixes. For an individual
word the code independently searches for an alternative completion,
testing prefixes from the end back to the first ambiguous one.
It asks for agreement on both center and radius. An oracle tasked
only with predicting the eventual center could ignore disagreements
in final radius.

## The disk can settle almost a whole walk earlier

**Theorem.** Among n-room walks the largest |T(forward) − T(reverse)|
is n − Θ(√n). So is the largest K − T with length known.

**Upper bound.** If the disk is established by room t, two corners
among the first t rooms can be at most t − 1 + √2 apart. More directly,
the disk centered at the first room of radius t − 1 + √2/2 already
contains the prefix. The final disk has area at least n, so

    √(n/π) ≤ Rₙ ≤ t − 1 + √2/2.

Thus T is at least of order √n in both directions. Both gaps are at
most n minus that lower bound.

**Construction.** Visit two opposite rim corners early, then spend
quadratically many steps in the interior. The first room supplies
indispensable evidence, so the reverse walk needs its very last room.
Here is an explicit route for any integer k ≥ 1. Letters are compass
directions in this display only. Exponents mean repetitions. Start at
room 1 facing north. The last W is the exit.

```text
head    (EN)^(12k)  WN  (WS)^(6k)
sweep   WNWN  (EN)^(3k)  WN  (WS)^(3k)
route   head  sweep^k  W
```

The implementation converts this to ordinary door strings.

    >>> from python.doors_core.reversal import interior_tail, path, history, summarize
    >>> w = interior_tail(1)
    >>> p = path(w)
    >>> len(w), summarize(history(p[1:-1])).established, summarize(history(p[-2:0:-1])).established
    (57, 27, 57)

To see why it works, write u = x + y and v = x − y. This scales
distances by √2 and turns room squares into diamonds with corners
one unit along either axis. Each step changes both coordinates by 1.

- The first run goes from (0,0) to (24k,0), increasing u at each
  step and alternating v between 0 and 1. WN takes it through
  (24k−1,−1) to (24k,−2) at room 24k+3. The return along WS
  decreases u to 12k with v alternating between −3 and −2.
- Each sweep starts at (12k,b) with b = −2 − 6j for j completed
  sweeps. WNWN takes it to (12k,b−4) via u = 12k−1 and 12k.
  The EN run reaches (18k,b−4) using levels b−3 and b−4.
  WN takes it to (18k,b−6). The WS run reaches (12k,b−6)
  using levels b−7 and b−6.
- These passes do not collide. Each long run in the transformed
  drawing is strictly monotone in u. On the shared level b−1
  between successive sweeps, the incoming run has u ≥ 12k+1 and the
  departing turn has u = 12k−1. The left turn also stays left of
  the outgoing EN run, and the right turn stays above the returning
  WS run. The final W is free for the same reason as the first step
  of another sweep. The entrance (−1,1) in these coordinates is never
  revisited. The compass string alternates horizontal and vertical
  steps in the original grid throughout.

In these coordinates take center (12k,−1) and squared radius
(12k+1)² + 1. The only rim points are

    (−1,0),   (24k+1,0),   (24k+1,−2).

Indeed, all other head corners have squared distance at most
(12k)² + 9. Sweep corners differ from the center by at most 6k+1
in u and 6k+3 in v. The sum of those squared bounds is strictly
below the proposed squared radius for k ≥ 1.

The first and third rim points form a diameter. The second cannot
replace either one. The only minimal certificate is therefore rooms
1 and 24k+3. The number of rooms is 12k² + 42k + 3. Every prefix
of length n ≥ 24k+3 up to that capacity works too, taking its next
step as the exit. Choosing k = ⌈√(n/12)⌉ works for every sufficiently
large n. Hence T is 24k+3 one way and n the other.

**Why certainty can lag just as far.** At the head's end, room
36k+3, and after every complete sweep, we can switch to WN repeated
as long as needed. The first west step clears the earlier pass,
then v decreases strictly into unused space. This alternative exits
the disk and can still continue to the prescribed length.

More precisely let L = 12k+6, the number of steps per sweep. For
large n, take the last sweep boundary with at least L more rooms
to visit. Fewer than 2L remain. Along the alternative, after L steps
the displacement in v alone exceeds the radius. The new path can
take its required exit too. Thus even at that late boundary the
observed prefix admits two different final disks. We have
K > n − 2L and T = 24k+3, proving the second claim.

## What can one history tell us about the other?

A decision belongs to the departure from room k, while a revision
records the arrival at k. After initialization all four combinations
occur.

| Turn | Disk grows | Disk stays fixed |
|---|---|---|
| Choice | Room 2 of `LLR` | Room 8 of `LLRLLRLL` |
| Compulsion | Room 3 of `LLR` | Room 4 of `LRRL` |

The entire forward decision sequence can agree while the revision
counts differ. Both `LLRLLRLLRLR` and `LLRLLRLLRRL` force rooms
3, 6, 9 and 11. The second revises again at 11. Conversely, `LLR`
and `LRR` have the same radii and revision times but different choices.
Even both decision sequences together can fail to identify the geometry.
In `LLRLLRLLRRLLRLLRLL` and `LLRLLRLLRLRRLRRLRR`, all four readings
give `..!..!..!.!.!..!..`. Their squared diameters are 40 and 45.

There is still a strong local restriction. Two identical turns in
succession bring the walker around three sides of a unit grid cell
counting the incoming edge. If there is another room, one of its doors
points back to the square before those turns. It must be forced on
any valid continuation. A forced turn can also have a more distant
cause, so this implication alone does not reconstruct the walk.

## Finite observations

`python3 -m python.examples.reversal --through 21` examines all **80,652** valid strings
of lengths 1 through 21, counting reflections and distinct legal exits.
Each gap column is a separate maximum absolute directional difference.
M counts revisions, F is the first final-center hit, T is permanent
attainment, and K is certification with known length. Travel is rounded.
The last column is a one-direction delay. The printed report also gives
extremizers, return counts and the equal-decision comparison.

| n | Valid | Δ max | M gap | F gap | T gap | Travel gap | K gap | Max K − T |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 6 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 10 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| 5 | 16 | 1 | 0 | 1 | 1 | 0 | 0 | 1 |
| 7 | 42 | 1 | 1 | 1 | 1 | 0.7071 | 0 | 1 |
| 10 | 178 | 1 | 1 | 2 | 2 | 0.7071 | 1 | 3 |
| 11 | 282 | 2 | 2 | 3 | 3 | 1.4142 | 1 | 4 |
| 15 | 1,842 | 2 | 3 | 6 | 6 | 2.1213 | 2 | 4 |
| 17 | 4,688 | 2 | 3 | 8 | 6 | 2.1213 | 3 | 6 |
| 18 | 7,480 | 2 | 3 | 8 | 7 | 2.1213 | 3 | 7 |
| 21 | 29,956 | 2 | 4 | 14 | 10 | 2.8284 | 4 | 10 |

The first revision-count discrepancy occurs at 7. No walk through
16 rooms loses a previously correct final center. Four 17-room strings
do. At 21, `LLRLLRRLLRLLRLLRRLRLL` settles at 21 versus 11, but
both directions certify only at 21. In `LLRRLRLRLRRLRLRRLRRLL`
the first hits are 15 versus 1. In reverse the starting center is
already right, is lost at 2 and becomes permanent at 19.

## An open symmetry question

**If the two decision sequences agree at every elapsed step, must the
turn string be a palindrome or equal to its reverse with L and R
exchanged?** Either symmetry suffices. In the first case the reverse
word is a global reflection, in the second it is the same word.
Both give equal revision times and equal radii.

We found no counterexample through 49 rooms. This is a separate
finite check with `python3 -m python.examples.reversal --symmetry 49`. For length
2h or 2h+1, grow both h-turn ends independently. Each already
determines the first h+1 decision flags, including the state reached
by its last step. A blocked state cannot occur in a full walk of
this length. Group the ends by those flags. Matching flags are
necessary, so only pair members of the same group.

Normalize the first turn of each end to L by reflection. Keep the first
end fixed, try both reflections of the second in reverse, and for odd
lengths try both middle letters. Discard the two known symmetries,
then check validity and both complete sequences. This covers every
possible exception up to global reflection. The tests compare this
method with ordinary exhaustive enumeration through length 13.

The completed occupied region forgets the direction. The contacts
retain enough information to balance the counts, but a count loses
the order. Whether two identical sequences of local freedoms force
a symmetry of the whole path is the question left by these experiments.
