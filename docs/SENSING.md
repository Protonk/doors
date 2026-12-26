# What reaches the reader?

[Cantor's walk](CANTOR.md) separates three operations. The walker
encodes a message in a path. Cantor measures the growing geometry.
An instrument chooses what to send to a reader. A perfect link cannot
undo a collision in either of the preceding maps.

The reader here knows the family, N, direction, coordinate frame,
policy, time schedule and instrument. When sparsity is assumed, it
is a promise made in advance. The walker knows the bits needed for
the encoding. Cantor sees every room, has unlimited resources and
computes exact disks for free. All costs below count what crosses
a specified link or how many rooms were built. They give no bound
on the computational difficulty of inference in general.

## Where the linear problem begins

For the detour family let P select the vertical center coordinate at
visits 13+4j in forward order, and H_S be the full transcript with
visits in S excluded from the geometry. With S = {1} we proved

```text
Y = P H_S(w_b) = 1 + b/2
z = 2(Y − 1) = b
y = A z = 2 A P H_S(w_b) − 2 A 1.
```

Here 1 denotes the all-ones vector. An instrument can subtract the
baseline before accumulating. The reader gets y. Without the omission,
Y = 1 and even the unprojected history, in both directions, is constant.
No subsequent deterministic choice of A can restore a single bit.

This is a family-specific affine restriction of an enclosing-disk
calculation. It would be wrong to apply the decoder to an unknown
walk just because a few center heights happen to be 1 or 3/2.

## Twenty-four totals

Use 64 detours in 278 rooms. Number bits j = 8r+c, with 0 ≤ r,c < 8.
Column j of A has three ones in rows

```text
r,   8+c,   16+((r+c) mod 8).
```

All other entries are zero. The instrument sees 64 normalized samples
and makes three counter updates per sample. Its grid is an addressing
convention. The walker need never have occupied an eight-by-eight
square. For a full end-to-end run in Python,

    >>> from python.doors_core.cantor import appraise, message, signal, samples, decode, counters, candidates
    >>> from python.doors_core.walk import place
    >>> rooms = place(message(signal([1, 10])))
    >>> len(rooms)
    278
    >>> y = counters(decode(samples(appraise(rooms, [1]))))
    >>> candidates(y)
    (1, 10)

**Proof of recovery.** An active cell always has three positive bins.
Two distinct cells share at most one bin. Any two of row, column and
diagonal determine the cell, even modulo 8. A false cell therefore
has at most two of its bins covered by two active cells. This proves
exact recovery for every support of size at most two. In particular
the zero vector decodes to the empty set.

The argument even gives uniqueness against **all nonnegative real**
competitors when the true vector is nonnegative and two-sparse.
A positive entry in a competitor must pass the same screen, and
each active cell has a private bin giving its amplitude. For the
binary experiment, sending just the 24 positive flags suffices.
Outside the promise, positivity gives only a candidate set.

**Finite check.** `python3 -m python.examples.cantor --check` tries
1 + 64 + 2016 = **2,081** supports. It constructs each 278-room
walk, computes the 64 scheduled omit-first heights from the geometry,
checks the decoded bits, then tests the counters. That is 133,184
samples. We reuse answers for identical retained extreme squares
and skip unsent visits. Discarded interior squares stay in the
convex hull as more rooms arrive. The tests also check complete
278-room histories on the two examples below and a two-cell input.

| Support | Rows with count 1 | Columns with count 1 | Diagonals with count 1 |
|---|---|---|---|
| 1, 10, 16 | 0, 1, 2 | 0, 1, 2 | 1, 2, 3 |
| 2, 8, 17 | 0, 1, 2 | 0, 1, 2 | 1, 2, 3 |

Every other count is zero. The screen leaves 1, 2, 8, 9, 10, 16, 17.
The sum of row counts fixes the weight at three. Checking all triples
from those seven leaves exactly the two displayed. This is the first
possible ambiguous **weight**, irrespective of precision. More samples
of the same 24 totals cannot help. One additional raw normalized
sample at index 1 separates these two alternatives.

### Which sparsity?

The hallway's B in reverse counts ones in its input. B is excess
coordinate variation **of the center path**. Total variation of the
binary message in its physical order is a different functional,

```text
TV(b) = Σ from j=1 to N−1 of |bⱼ − bⱼ₋₁|.
```

For example a block of ten internal ones has TV = 2, while three
isolated internal ones have TV = 6. Rearranging indices can preserve
weight and change TV. If b is constant on known blocks, write b = Gq
where G copies the block values. The instrument on q is AG. One raw
height per block already suffices under that promise. If only the
number of jumps is known, knowing b₀ and recovering the signed first
differences is a different inverse problem.

**A failure of two tempting objectives.** The two triple indicators
both have ℓ₁ norm 3 and TV 6. Every nonnegative fit has ℓ₁ norm 3
by summing the row counts. Their half-and-half mixture is a feasible
fractional vector with four runs of height ½, hence TV **4**. Even
with bounds 0 ≤ z ≤ 1, minimizing TV would prefer a different
solution over either truth. On the binary alphabet both truths tie.
A structured prior can help only if it actually separates alternatives.

### Relation to compressed sensing

* [Candès, Romberg and Tao](https://arxiv.org/abs/math/0409186) study
  reconstruction from incomplete frequency data by ℓ₁ minimization,
  including a connection to piecewise constant signals.
  [Poon](https://arxiv.org/abs/1407.5339) analyzes TV recovery for
  gradient sparsity with noisy Fourier samples and the role of the
  sampling distribution. Our three-bin columns are deterministic,
  and the explicit triple trade shows why the measurement assumptions
  matter.
* [Baraniuk, Cevher, Duarte and Hegde](https://arxiv.org/abs/0808.3572)
  study how structured support models change recovery. Here the
  family promise, the sparsity promise and any block structure are
  separate pieces of prior information.
* [Kueng and Jung](https://arxiv.org/abs/1603.07997) study robust
  nonnegative recovery and properties of binary measurement matrices.
  The small instrument above uses an elementary covering argument.
  Its noiseless two-sparse guarantee alone gives no uniform stability
  theorem for arbitrary real signals.

These are intellectual comparisons. We claim neither novelty nor
a transfer of random-matrix or Fourier recovery guarantees to Doors.

## Can a disk do the pooling?

### Positive example on exactly the same path

An appraiser can retain only visits 13+4i and 13+4j, i < j, and
report once at the second arrival. The two squares have center
midpoint equal to their disk center. Thus

```text
Y = bᵢ + bⱼ
4R² = (2(j−i)+1)² + (1+2|bᵢ−bⱼ|)².
```

One geometric report gives a pair sum, and its radius distinguishes
agreement from disagreement. The pair sum alone loses the order of
01 and 10. Different retained pairs implement any chosen graph of
such sums. For instance, on a triangle recover twice each bit by
adding its two incident sums and subtracting the opposite one.
These are separate prescribed appraisals if their retained sets
are incompatible. Changing the frame rotates or reflects center
components, and leaves the radius invariant. Reversal and delays
can change which squares enter a report.

### Obstruction for any local bit encoding

Suppose each visit's location depends on at most one bit, possibly
the same bit at several visits. The full binary cube is allowed.
Fix a reporting time and retained index set independently of the
message. Then **any scalar function of that one disk that is affine
on the cube has at most three nonzero bit coefficients**.

Choose a message of maximum squared radius for this query. At most
three corners certify its disk. Freeze the at most three bits needed
to keep those rooms in place. Every completion still contains the
certificate and cannot have larger radius by maximality. Uniqueness
fixes the entire disk on that subcube. An affine scalar constant on
the subcube must have zero coefficients on all free coordinates.
An empty query is constant. The argument also bounds the union of
the supports of simultaneously affine output components.

Even without linearity, an adaptive reader restricted to these
fixed-index disk queries needs at least ⌈N/3⌉ reports in the worst
case to identify arbitrary messages. At each query repeat the
maximum argument on the surviving subcube. A possible transcript
continues to leave at least N−3q free coordinates after q reports.
The query at each step must be determined by earlier reports and
public information. A private message-dependent choice of retained
indices could itself encode the answer.

### Stronger obstruction on this strip, even for one active bit

On the Q family a single fixed query, including its **entire disk**,
depends on at most **four** bits. This bound does not require
affinity. For retained leftmost and rightmost columns L,R set d = R−L.
They are fixed by the visit indices. If d < 5, at most five consecutive
columns meet at most three of the disjoint two-column detours. At
d = 5 at most four fit, and meeting four requires variable squares
at both extremes.

For d ≥ 6, compute the disk of just the retained rooms in columns
L,L+1,R−1,R. Its center (u,v) has 0 ≤ v ≤ 3. For any inner room
at x with l = x−L ≥ 2 and r = R−x ≥ 2, the horizontal square
g(x) = (|x−u|+½)² is at least lr **below** the linear interpolant
of g(L),g(R). Indeed the quadratic term saves lr and the absolute
value term is convex. The vertical square is at most 49/4, versus at
least 1/4 at each endpoint. If d ≥ 8, then lr ≥ 2(d−2) ≥ 12, so
the discarded rooms already fit.

For d = 6,7 we only need to examine queries meeting at least four
distinct bits. They cannot include y = 3. The rightmost such column
in Q is 2 and the fourth bit cannot start before column 10. The
other end is symmetric. With all heights in [0,2], the vertical
cost difference is at most 6 and lr ≥ 8 suffices. Again only the
outer two columns on each side matter.

Thus four is an upper bound. In every case of four dependencies,
both extreme columns must include variable rooms, and the entire
query lies in the strip of detours with y between 0 and 2.
On the zero input, switching either one of the two extreme bits
on by itself gives **the same disk**. The high outside corner and
the opposite low corner force the rectangle's disk in either case.

In particular a reader promised at most one upstairs detour still
needs at least ⌈N/4⌉ such queries in the worst case. Follow the
all-zero transcript. Any bit outside the union of the queried
dependencies could be switched on without changing a single reply.
This rules out a logarithmic search by selected individual disks on
this family, even with arbitrary fixed subsets at each query and
unlimited precision. It says nothing against an external instrument
that pools many observations before sending its answer.

**Four is attained.** In a group of four consecutive detours starting
at index j retain only visits 14,17,22,25 each shifted by 4j.
Their horizontal offsets from the first are 0,1,4,5. Here is the
entire response to at most one upstairs bit in that group.

| Active offset in the group | Y | R² |
|---|---:|---:|
| None | 0 | 37/4 |
| 0 or 3 | 1 | 45/4 |
| 1 or 2 | 1/6 | 85/9 |

The first two cases have opposite corners of the bounding rectangle.
In the third use local coordinates with leftmost center x = 0. For
offset 1 the two outside bottom corners (−½,−½),(11/2,−½) and
(½,5/2) force the circle with center (5/2,1/6). It contains the
other corners. Reflect for offset 2. So each of the four single
flips can change one disk. The response on the full cube need not
be affine.

For N divisible by four, screen disjoint groups this way. At most
one group tests positive, and its height tells which pair to inspect.
One last query retaining only one variable room of the first member
of that pair gives its center.

**This is optimal when 4 divides N.** After N/4−1 replies on the
all-zero branch at least four possible singletons remain alongside
zero. To finish in one more query the disk must depend on all four,
but then the two extreme flips tie as proved above. The exact
worst-case cost is **N/4 + 1**, or 17 reports for 64 detours. We
allow retrospective queries on the recorded walk, or extra observers
whose reports can be requested as needed. A single fixed cumulative
appraisal has no such freedom.

### Let a choice move the rest of the walk

Change the encoder. Starting at the origin, each bit specifies three
east steps, each immediately followed by a vertical step. The three
vertical increments are +1, 2b−1, +1. Exit east after the last block.
Each new column is fresh. The walker stays between the initial and
final heights of each block, and block endpoints rise strictly.
At visit 6k+1 the entire prefix fits in the rectangle with opposite
rooms (0,0) and (3k, k+2Σᵢ₌₀…ₖ₋₁ bᵢ). Their outside corners force
the bounding rectangle's disk. An ordinary full-history report gives

```text
Y₆ₖ₊₁ = k/2 + Σᵢ₌₀…ₖ₋₁ bᵢ.
```

The geometry therefore gives dense prefix sums. Subtract two
baseline-corrected reports for an interval sum. An appraiser retained
from block boundary i through boundary j gets the average of those
two endpoint heights, with the same rectangle proof. A one at an
early step translates many later rooms, breaking the locality
hypothesis of the obstruction.

### Two heights instead of 24 counters

Here is a deliberately long example of physical pooling. The walker
must be able to replay the input. Use labels a = j+1 in {1,…,64}.
In a first stage repeat each bit a times in the staircase. In a
second stage repeat it a² mod 67 times. The two stages use 2,080
and 2,139 blocks. The same Cantor includes every room. At visits
12,481 and 25,315 transmit the vertical center coordinate after
subtracting the known k/2 baseline. This yields

```text
U = Σ a bₐ₋₁            V = U + Σ (a² mod 67) bₐ₋₁.
```

The instrument or the reader can subtract the baseline. To prove uniqueness
pad the two active labels with zeros if necessary, calling them p,q.
Then U = p+q and V−U ≡ p²+q² modulo 67. Thus their product modulo
67 is [U²−(V−U)]/2 modulo 67. Sum and product determine the unordered
roots of a monic quadratic in the field of 67 elements. Every label,
including padding, has a different residue. The implementation simply
tries the possible pairs with the received sum. Both methods also
handle the zero message.

    >>> from python.doors_core.cantor import pooled_walk, recover_pair
    >>> word, visits = pooled_walk((1, 10))
    >>> len(word), visits
    (25315, (12481, 25315))
    >>> rooms = place(word)
    >>> heights = [(6*rooms[k-1][1] - (k-1))//12 for k in visits]
    >>> heights, recover_pair(*heights)
    ([13, 71], (1, 10))

The example uses the proved rectangle formula to avoid recomputing
25,315 general disks. Tests check every room against both relevant
rectangles, ordinary exact disks for short staircases, and all 2,081
inputs through the two-sum decoder. The formula also reveals where
the work went. The walker has integrated repeated inputs into his
position. A reader given that position at the two boundaries could
use it directly.

### Account for the link

Assume the two-sparse binary promise and known timing throughout.
These are sufficient fixed widths for exact digital transmission,
excluding the shared protocol, timing and addressing.

| Arrangement | Rooms | Input to instrument | Reader receives | Bits |
|---|---:|---|---|---:|
| Full Q appraisals, both ways | 278 | 556 disks | Same transcript for every input | 0 useful |
| Omit first | 278 | 64 heights | 64 binary levels | 64 |
| Omit first, pool | 278 | 64 heights | 24 totals in {0,1,2} | 48 |
| Omit first, test positivity | 278 | 64 heights | 24 flags | 24 |
| Repeated staircase | 25,315 | Two heights | Two integers U,V | 15 |

Here U ≤ 127, and V ≤ 127+2·66 = 259 by a loose bound. The actual
largest two distinct-label contributions to V are 123 and 115,
so V ≤ 238 and eight bits suffice alongside seven for U. A fixed
index into a known list of 2,081 possible supports takes only 12 bits
and 11 are insufficient. The index requires an encoder allowed to
identify a whole support first. When testing triples the counter
alphabet extends to 3 and still fits two bits per total. For arbitrary
64-bit messages a bin can reach 8. None of these widths prices a
free exact disk as a single bit.

## Buying robustness

Fix s ≥ 1 and allow every binary message of weight at most s, including
zero. For each numerical channel F let δₛ be the least distance between
outputs of two different permitted messages. The units and norm matter.
Use the raw heights at visits 13+4j unless specified otherwise. The
following statements are deterministic, with separate error models.

### Separation before transmission

| Channel | δₛ in ℓ∞ | δₛ in ℓ₂ |
|---|---:|---:|
| All obligations on Q, even both histories | 0 | 0 |
| Omit first, one height per bit | 1/2 | 1/2 |
| q copies, using distinct useful visits or observers | 1/2 | √q/2 |
| Omit 5, one height at 14+4j | 1/8 | 1/8 |
| 24 integer totals for s = 1 or 2 | 1 | √3 |
| 24 integer totals for s ≥ 3 | 0 | 0 |

For repeated heights each differing bit changes q entries by ½.
The closest pair can be zero and a singleton. Both full omit-first
transcripts supply three useful heights per bit per direction. A
one-bit change also changes R² by 5/4 at each of those three visits.
We leave R² out of the norms to avoid implicitly choosing a conversion
between lengths and squared lengths.

For the integer totals, distinct weights change the sum in each of the
three groups, costing at least 3 in squared distance. At equal weight,
a squared distance below 3 could only move one unit between two bins
within a single group. But the sum of diagonal indices with multiplicity
is the row-index sum plus the column-index sum modulo 8. A single move
to a different bin violates this identity. Zero versus a singleton
attains √3. The ambiguous triples prove the last row.

### Rounding and bounded errors

* With nearest-half-unit rounding, both nominal omit-first heights
  survive exactly. With nearest-integer rounding and ties upward, 1
  and 3/2 map to 1 and 2. With ties downward both map to 1. A known
  threshold at 5/4 needs only one output bit. The tie convention
  can matter more than the number of displayed digits.
* If the received raw height is Y+e with |e| ≤ ε independently
  **allowed** at each coordinate, ε < 1/4 is sufficient and sharp.
  At equality an adversary can send the midpoint on every differing
  copy. Repetition cannot improve this worst-case threshold. For
  omit-5 alone the uniform threshold is 1/16. If the entire error
  vector instead has bounded ℓ₂ norm, nearest-codeword recovery
  succeeds below √q/4 for q omit-first copies. Again the midpoint
  proves sharpness.
* For noise added **after** pooling, rounding each integer total
  recovers it when the error magnitude is below ½. For errors added
  **before** normalization and pooling, an eight-term total may err
  by 16ε, giving the sufficient condition ε < 1/32 for that procedure.
  If the instrument can threshold each raw sample first, ε < 1/4
  suffices. This choice changes what computation the link delegates.

The omit-5 channel illustrates complementary weaknesses. Index the
physical bits from the left. Its gaps in encounter order are
1/8, 3/8, 1/2, 1/2, … . For N ≥ 4 a second omit-5 observer coming
from the other end restores worst-case ℓ∞ separation 1/2. At every
index at least one observer is past the two weaker positions.
One omit-first observer achieves the same margin by itself.

### Lost reports and lost observers

Erased positions are flagged. If q useful copies are sent per bit,
any q−1 erased scalar reports are harmless. Erasing the q copies
of a single bit defeats recovery even at sparsity one. With r
arbitrary binary substitutions and e erasures the repetition code
guarantees correction when 2r+e < q by majority of the survivors.
Since a zero message and a singleton attain distance q, this is sharp
as a uniform guarantee. For the full modified transcripts q = 3
or 6, counting one whole disk as one erasure. No other report changes
with that bit.

Compare a fixed **2N payload bits**, with known time slots and no
charge for clocks. Assume only the stated link faults. Each direction
requires another traversal or access to a recorded route.

| Use of budget | One arbitrary erased report | One entire observer lost | Worst-case raw error before digitization |
|---|---|---|---|
| One time per bit, two-bit quantizer with boundary at 5/4 | Can lose a bit | Fails | < 1/4 |
| Two times per bit from one observer, one threshold bit each | Recovers | Fails | < 1/4 |
| One time per bit from each end, both omit first | Recovers | Recovers | < 1/4 |

For the first row put two of the four bins on each side of the
decision boundary and saturate outside the range. A report erasure
removes its whole payload. The table distinguishes the failure of
one link from the loss of the underlying walk. A second observer
buys a separate failure domain only when the links really can fail
separately.

Even a noiseless **full-obligation** first observer has zero
separation. An opposite observer with one omission can restore all
bits where arbitrary precision and extra times on the original
channel are useless. Reversing alone cannot do it. With two full
obligations the separation is still zero. Also, two incomplete histories
can complement one another. Let both omit the first room, and
additionally omit the two variable visits of every odd physical bit
for one observer and every even physical bit for the other. Neither
can see the deleted bits. The surviving sampled diameters and containment
proofs are unchanged. Together they read everything with N one-bit
reports and no redundancy.

### Changing the rooms

Keep paths, collision rules and centers fixed. Change only the squares
Cantor must enclose. This model is distinct from communication noise.

**Common side length a > 0.** At the selected first visit in each
detour the horizontal span becomes t+a. The opposite corners still
have the same midpoint. A one-column inset saves t+a−1 in squared
horizontal distance. The vertical excess of the y = 3 rooms in the
full or lower case is 3+a, and the excess for y = 0 or 3 in the
modified upper case is 2+a. Since t ≥ 4, the diameters still work.
The sampled heights and their margins survive exactly. This argument
claims invariance only for those samples.

**Independent perturbations.** Suppose each original corner of each
retained square moves by at most η in Euclidean distance, with
correspondence preserved. This includes independent changes of
rectangular dimensions about fixed centers when the half-diagonal
of the change is at most η. At a nominal report c,R the new radius
is at most R+η. Hence every old forcing corner lies within R+2η of
the new center c′. Average squared distances with the old certificate
weights to obtain

```text
|c′−c|² ≤ (R+2η)² − R² = 4η(R+η).
```

Thus 2√(η(Rmax+η)) < 1/4 suffices for every nominal threshold
decision. For N = 64 the first-phase modified radii are below 66,
so η = 1/5000 suffices. This conservative bound deteriorates with
length. No adversarial independence or cancellation across observers
is assumed, and arbitrary perturbations could also break a formerly
exact collision.

### Moving a sample by one visit can beat adding an observer

Here is a sharper answer for a narrower dimension model. Keep all
centers fixed. Let each rectangle have independently chosen horizontal
and vertical half-widths within ε of ½, with sides parallel to the
axes. Keep the omission of room 1. Errors in observation are zero.
We compare the first and second visits to each detour.

**The first sample admits no uniform positive tolerance.** Choose any
small ε > 0. For a late detour, t = 4+2j, the disk just before the
first sample is D(t,3/2,2) in the [block proof](CANTOR.md#disk-proof-for-every-visit).
Leave all other rooms alone and reduce the half-width in x of
both variable rooms of this detour by ε. Its first room now saves
ε(t+1−ε) in squared horizontal distance. Once that reaches 3, even
the lower square fits the previous disk. The upper one always fits.
The two **entire disks** at that sample coincide. Later first-phase
samples still have their original diameters and the shrunk earlier
rooms fit. Only this bit was changed.

Choose the middle detour of an odd-length message. The reverse
observer meets the other shrunk room first, at the same local t.
Both first-phase channels now lose this bit, even for sparsity one.
The exact test uses ε = 1/1000, N = 2997 and t = 3000. This collision concerns the selected reports. Other times can
still reveal the bit.

**The second sample has a uniform guarantee.** For every length,
ε ≤ 1/1000 suffices to decode by comparing Y at visit **14+4j**
with 5/4. In the new outermost column h = 5+2j there is only the
variable square. The fixed y = 1 square in that column arrives one
step later.

Here are explicit conservative bounds. For h < 17 the nominal radius
is below 9 and the displacement of each corner is at most √2/1000.
The preceding general bound puts the center shift below 1/4.

For h ≥ 17 first enclose just the two outside columns. Their room
centers are (0,1), (0,2), and (h,2b). Write (u,v),R for this disk.
Its center lies in [0,h] × [0,2] by projection and the farthest-corner
formula for rectangles. Testing the center (h/2,1) and using the
outside horizontal extremes gives

```text
h/2 + |u−h/2| + 0.499 ≤ R ≤ √((h/2+0.501)² + 1.501²).
```

In particular |u−h/2| < 1/4. Every interior corner has horizontal
distance at most h/2−0.249 and vertical distance at most 3.501,
including Q. Since

```text
(h/2+0.499)² − (h/2−0.249)² = 0.748(h+0.250) > 3.501²,
```

all these corners fit. Take any convex combination of supporting
corners giving the center. At the left they must be outside left
corners and at the right outside right corners, since u is strictly
between the room centers. The weight λ on the right is at least
(u+0.499)/(h+1.002) > 0.45 by the horizontal coordinate.

* If b = 0 and v ≥ 5/4, the right support is at the bottom.
  Then v ≤ 2.501−3λ < 5/4, a contradiction.
* If b = 1 and v ≤ 5/4, the right support is at the top.
  Then v ≥ 0.499+2λ > 5/4, again a contradiction.

So under this particular physical error model, moving each sample
one visit later preserves a uniform margin for arbitrary message
lengths. Doubling the number of opposite first-phase measurements
could not guarantee even injectivity. The cost of the change in
schedule is one step of latency per bit, with the same payload.

**Open questions.** What is the optimal query count for two upstairs
bits? How short can a walk with a bounded number of repetitions be
while still giving two robust pooled heights? What is the sharp
uniform half-width tolerance at the second visit?
