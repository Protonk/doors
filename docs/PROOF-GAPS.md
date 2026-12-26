# Proof gaps and repairs

Keep the original issue here when an argument changes. The
[claim registry](../lean/claims.json) records the current status. The
[formalization map](FORMALIZATION.md) explains how to inspect a statement.

## Repaired estimates

**REC-022 · One unit of missing slack.** The earlier forward argument
in [RECOVERY.md](RECOVERY.md) credited *both* variable columns with at
least h+1 squared units after the join. In the translated drawing the
anchors are at 0 and h+1, so W = h+1. At z = h−1 the saving z(W−z)
is 2(h−1). At z = h it is **h**. In the first block h = 14. This
still pays the maximum cost of 14 at center height 7 when moving from
row 1 to row 0. Containment allows equality. A strict-interior argument
using only this estimate would fail. The correction also works down to
the padded lower height −4. Compare [the proof](../lean/Doors/Construction/Hidden.lean)
and GEO-012.

**CAN-015 · Three squared units in the hallway.** The earlier proof in
[CANTOR.md](CANTOR.md) charged two extra squared units for a square in
the third column. A two-column disk has center x = ½. Its horizontal
squared cost goes from 1² to 2², a difference of **three**. A narrow
top above an earlier visit to x = 2 requires height at least 3. Row 1
reaching x = 2 forces row 2 to start there. Every extra square is at
least one row in from each extreme, so the vertical saving suffices.
The exact travel identities survive. See
[HallwayDisk](../lean/Doors/Construction/HallwayDisk.lean) and CAN-004.

**GEO-018 · Equality in the slack budget.** The non-strict argument at
the first write allowed 14 units of vertical cost for 14 units saved.
That proved coverage. To exclude membership in *every* minimal support,
we need strict interior after the join. At a strictly intermediate column,
the same horizontal endpoint of a unit square cannot simultaneously
maximize distance at both ends and have equal costs there. The new
[interpolation lemma](../lean/Doors/Geometry/Slack.lean) proves strict
slack even if the cost uses the entire budget. It uses the positive
width of the squares.

## Hypotheses worth challenging

**OBS-003 · Which record is being checked?** All genuine minimum disks
already cover the rooms. To locate the loss of evidence for minimality
we must allow a proposed disk to be wrong. The five-room record gives
the reader actual distances to the proposed center, with multiplicity.
It hides the correspondence of distances to corners. The example
changes only the last proposed disk relative to the second true history.
The separate rational certificate checker also checks a supporting
witness against the actual rooms and rejects the inaccurate submission.
The reconstruction in OBS-001 is a mathematical inverse.

**SUB-009, SUB-011 · Which verdict?** Review of a pass proposal asks
whether the indicated precision suffices under the strict rule. The
observer supplies a trusted record of the message before seeing the
proposal. If the record could depend on the proposal, a single bit
giving its verdict would suffice. Also, a proposal can be impossible
to judge on *every* input yet have a definite verdict on some inputs.
A visible one always refutes a request for coarse at that position.
The [review theorem](../lean/Doors/Results/Review.lean) keeps these
quantifiers separate from the correctness of a proposed disk in OBS-003.

**REC-035 · What the observer can see.** A minimal forcing set supplies
a lower bound. Coverage still has to be established. REC-036 checks
coverage for every member of the public family, without authenticating
that a particular walk belongs to it. Revealing a chosen basis could
communicate through the selection procedure. The theorem concerns the
whole unordered family of all bases.

**CRT-006, CRT-007 · Which calculation removed the signal?** A control
with one rounding at p+1 changes two conditions at once. At p, rounding
the exact squared distance upward just once leaves *every* strict retry
unchanged. An inclusive comparison against m+1 then eliminates every
retry. Direct exact comparison also settles the question immediately.
The [matched controls](CERTIFICATES.md) separate representation,
evaluation order and acceptance. A replay computes both passes even when
one would have sufficed. Only the strict bits are identified with those
of the adaptive verifier.

**CRT-005 · Small disks and registration.** The wide rule can retry at
a true minimum disk of a general collection. With rooms (0,0), (2,0)
the first upper bound at the second room is 6, above the cutoff 4.
The p ≥ 4 theorem uses both precision and an origin bound. The finite
legal-prefix check in Julia is separate. The projection proof needs no
small-disk census.

**ARI-002 · Which corner?** The supplied disk must already cover the
corner. With m = 2, center (0,1), corner (−3/2,5/2), both doubled
coordinates are odd and the origin bound holds. The squared distance
is 9/2. At p = 2 the interval [3,8] touches the cutoff 3. At 4 bits
the test certifies greater. ARI-021 checks these outcomes and proves
that this unsuccessful verification supplies no Boolean. ARI-005
derives containment from the exact prefix minimum at every arrival.

**ARI-006 · In which frame?** Euclidean registration carries disks and
histories (GEO-016, GEO-017, REV-008). At m = 4 a room centered on the
test disk's center incurs no retry at (0,0) and a retry at (8,0). The
separate coordinate conversions change. These are tests on supplied
disks, with no claim that either test disk is the minimum for the one
room. The theorem for walks uses the first room at the origin to derive
cx² + cy² ≤ m. [FlagWord](../lean/Doors/Construction/FlagWord.lean)
subtracts one from the written proof's x values before the arithmetic
is specified. The older Cantor detours use true for height 2. The
flag construction uses true for height 0.

**ARI-005 · Initialization and repeats.** A first room touches the rim
but m = 0, and its first calculation is exact. The formal geometric
observation requires positive m. A minimum covering two distinct rooms
cannot have m = 0 (`IsMinimumDisk.radius_positive`). Thus the rule agrees
with excluding initialization on legal walks. The proof for arbitrary
lists beginning at the origin also allows repeated copies of that room.

**REC-005 · Padding and public knowledge.** The reverse slack estimate
with padding uses N ≥ 2. For arbitrary padding the decoder `decodeN`
is told N. For the canonical remainder 0 through 43, N is determined
by the room count. Recovery at every length from 118 therefore requires
no private length field. Legality and the positive-message length formula
are stated with nonempty input. Empty lists help define the recursion.
They do not constitute an extra 30-room example.

**CAN-017 · What was forgotten?** Dropping a report after appraisal
cannot recover even one bit of the Cantor family at fixed N. The decoder
needs a different appraisal from the beginning. The Lean history keeps
the first time slot empty. The portable files store the nonempty part,
which shifts the zero-based sample from 12 + 4j to 11 + 4j.

## Where the model ends

* The real minimum is defined by existence and uniqueness. The independent
  rational algorithm in Julia or Python may supply a candidate. GEO-013
  and GEO-014 verify *accepted* diameter or strict triangle certificates.
  We have no general completeness proof for producing those certificates
  or verification of the external minimum-disk search. REC-028 establishes
  the decoding consequence of acceptance in Lean.
* The verifier assumes exact integer operations on scaled values and
  arbitrary exponent range for its binary grid. It models separately
  rounded inputs and every subsequent operation. It does not verify
  MPFR, Julia, the interval library, a compiler, a finite exponent limit,
  decoration propagation or exceptional hardware behavior. Awareness of
  this distinction matters for very large walks.
* In Lean an inverted interval gives `failed`. Overlap without equal
  singletons gives `unresolved`. Julia's general interface can return
  `Unresolved` for unusable enclosures too. The Julia recovery driver
  throws on failed certification. Lean returns `none`. Neither path
  publishes an ordinary false bit for verification failure. REC-013
  rules out that path in the mathematical model.
* At m = 0 the Julia `extra=2` control uses max(2,1+2) = 3 bits.
  ARI-007 uses p+2 = 4. Both calculations at the initial room are
  exact. The portable test uses the Julia convention in all three
  languages. The main p then 2p policies coincide at initialization.
* `decodeFlags` is a total mathematical function. Julia rejects a
  malformed unpadded length. The equality on the stated family makes
  no promise about malformed messages. Disk histories include only
  center and squared radius. The portable support witnesses and
  diagnostic attempts would be additional reader observations.

## Remaining questions and dependencies

* CRT-019 uses the externally supplied exponent bound CRT-018. The
  [reduction](../lean/Doors/Construction/Exceptions.lean) checks n < 30
  with kernel reduction. Only the exclusion of larger exponents relies
  on Beukers. CRT-012–015 require no number theory. Policies in these
  results see only m. Access to more of the arithmetic trace, adaptive
  state, or a different way to combine corner reports gives a new
  observation problem.

* The older Cantor precision experiment has an unconditional arithmetic
  table (ARI-014). The explicit p+1 erasures 1, 4, 89 and the six shared
  lengths 1, 4, 7, 89, 92, 177 follow in ARI-009 and ARI-010 given
  `RamanujanNagell`. This proposition says that x²+7 = 2ⁿ over naturals
  forces x in {1,3,5,11,181}. It is an ordinary hypothesis, never a
  declared axiom. REC-000 does not use it.
* CAN-003 still uses an external finite fork census for minimality of 26.
  The checked family supplies the upper example. ARI-020 uses the same
  census for the first disclosure by retry totals on general walks.
  A reusable next step would be to verify a finite tree of admissible
  prefixes and attach rational certificates at its forks.
* The stream theorems give finite moduli for prefix agreement. A bundled
  topological homeomorphism, the omission classification beyond the first
  room, the sharp window threshold, and the larger sensing and robustness
  results remain outside the checked statements.
* The logical reversal examples assume a known total length. The long
  settlement and certification gaps (REV-004), linear revision gap
  (REV-018), symmetry question (REV-019) and optimal recovery rate
  (REC-007) retain their separate statuses. A count of messages or
  decisions here implies no runtime or storage comparison.
