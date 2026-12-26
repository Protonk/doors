# Arithmetic recovery in Lean

Start with [REC-000, `Doors.Results.recovery`](../lean/Doors/Results/Capacity.lean).
For each **positive** N there are exactly 2ᴺ distinct walks in the displayed
family, each legal and of length 44N + 30. Every message gives the same
forward sequence of minimum disks. The reverse sequences also agree across
messages. A reader of the forward retry bits recovers the message. A reader
of every value of a never-cleared flag gets the same transcript for every
message.

The statement quantifies over all messages. Its only explicit premise is
positivity of N. To see what the statement means, read `Carries` in the
same file. In particular the decoder has type `List Bool → List Bool`.
Verification returns an option. A theorem asserting that decoding gives
`some` of the input also rules out failure.

A second route starts with [Which certificate did you ask for?](CERTIFICATES.md).
[CRT-012 through CRT-014](../lean/Doors/Results/Certificates.lean) describe
exactly which messages a fixed certificate policy can distinguish, then
construct every coordinate projection and count the compatible messages.

## Reading the evidence results

These statements distinguish two questions about an observation. Can the
reader recover which walk was taken? Can the reader check a *submitted*
disk history whose correctness is in doubt?

* [OBS-001 through OBS-004](../lean/Doors/Observation/Labels.lean)
  compare two records. `full` associates the proposed disk with the
  four squared distances of the current room in SW, NW, SE, NE order
  and its strict diagnostic. `forget` takes the multiset within each
  arrival. `audit_iff` gives a mathematical test on the first record.
  `no_audit` rules out every such predicate on the second, even on five
  legal rooms, even when each proposed disk contains the whole prefix.
  [The fork](../lean/Doors/Observation/Fork.lean) checks the two
  words and their actual reports with ordinary kernel reduction.
  [OBS-005 and OBS-006](../lean/Doors/Results/Readings.lean) remove
  even the flags. On accurate reports the remaining distances still
  recover the message.
* [OBS-007–011](../lean/Doors/Observation/Labels.lean) restrict both
  tasks to the same two walks. The truthful records identify the walk.
  Submitting the first history on the second walk produces the first
  record again. Every proposed disk still covers its prefix.
* [GEO-019–021](../lean/Doors/Geometry/Basis.lean) define the lower
  bound directly against every real candidate center. A site is a visit
  index and a doubled corner. A basis is an inclusion-minimal finite
  forcing set of supplied sites. A set of such sets carries no ordering
  or witness-selection information. There is always at least one basis
  on a nonempty prefix. [REC-035 and REC-036](../lean/Doors/Results/Evidence.lean)
  give common bases and a uniform covering and lower-bound certificate for
  every nonempty prefix in both directions. The coordinates stay fixed.
  In each direction index zero denotes its own first room.
  [REC-037](../lean/Doors/Results/Evidence.lean) checks that the public
  family and direction suffice for review with no private observation.
  It uses mathematical equality of disks.
* [REC-032](../lean/Doors/Construction/Active.lean) excludes the optional
  contact from every basis at the write. [GEO-018](../lean/Doors/Geometry/Slack.lean)
  strengthens the interpolation estimate at interior columns. It makes
  [REC-033 and REC-034](../lean/Doors/Construction/Hidden.lean) strict.
* [SUB-001–006](../lean/Doors/Observation/Submission.lean) concern the
  identity of a sufficient pass submitted on each write. An admissible
  sender can promote a coarse success to a fine submission. With at most
  t promotions per input the optimal guaranteed number of compatible
  messages is 2^t for 0 ≤ t ≤ n. A constant admissible submission is all
  fine. Its total excess on the n-cube is n·2^(n−1).
* [SUB-007](../lean/Doors/Observation/Submission.lean) names the policy
  that submits fine on a designated set and the first sufficient pass
  elsewhere. [SUB-008–014](../lean/Doors/Results/Review.lean) test a
  proposed pass string against the strict rule at the writes.
  [Recovers, Reviews and Reviewable](../lean/Doors/Observation/Reader.lean)
  specify the reader's inputs. For a trusted observation fixed independently
  of the proposal, the ability to check every proposal is equivalent to a
  decoder. With k positions visible under a replay policy, exactly 2^k
  proposals can be judged on all messages. They are the outputs of the
  SUB-007 policy designating the hidden positions. The least worst-case
  budget for valid, reviewable outputs is n − k.
  [SUB-015](../lean/Doors/Observation/Pass.lean) checks that the pass
  protocol agrees with applying the strict test to all four upper
  endpoints at the proposed precision, including an optional fine pass.
* [LAT-001](../lean/Doors/Walk/Lattice.lean) counts the two directions
  of the first vertical edge of a rooted alternating self-avoiding walk.
  [A322419](https://oeis.org/A322419) uses the edge count including both
  gates. [A001787](https://oeis.org/A001787) counts the same quantity
  as SUB-004. The OEIS identifications are bibliographic. Neither table
  is an input to Lean.

[Python](../tests/test_evidence.py) checks all four-label observations
of two bits, the five-room example, supplier sets and the sequence
conventions. [Julia](../julia/test/recovery.jl) checks the three
transactions and tests all proposals against the full replay histories
for every mask on three bits.

## Follow a claim

From the repository root, with [Elan](https://github.com/leanprover/elan)
on the path, fetch the pinned dependencies and Mathlib build cache once.
The project pins Lean 4.33.1 and records every resolved dependency revision
in [the manifest](../lean/lake-manifest.json). Keep that file when building.

```sh
export LEAN_NUM_THREADS=1
(cd lean && lake exe cache get && lake build)
python3 tools/claims.py show REC-000
python3 tools/claims.py definition Doors.Results.Carries
python3 tools/claims.py show REC-003
python3 tools/claims.py dependencies REC-003
python3 tools/claims.py audit
```

The first three queries move from a statement to its definition to a single
obligation. To inspect the underlying proof without the Python utility,
open [Recovery.lean](../lean/Doors/Results/Recovery.lean) or ask Lean directly.

```sh
cd lean
lake env lean --stdin <<'LEAN'
import Doors
#check Doors.Results.recovery
#print Doors.Results.Carries
#print Doors.Results.recovery_read_clear
#print Doors.decodeFlags
#print Doors.decodeN
#print axioms Doors.Results.recovery
LEAN
```

For a concrete challenge, try dropping the frame restriction. Add this
to the input above before the final `LEAN`. The test room is at the
disk center in both positions. Translating by eight units changes what
the verifier reports.

```lean
example : Doors.verifyRoom 4 0 0 (0,0) ≠ Doors.verifyRoom 4 8 0 (8,0) := by
  obtain ⟨a,b⟩ := Doors.translation_changes_retry
  rw [a,b]
  decide
```

The [registry](../lean/claims.json) names claims independently of exposition.
Keep an ID when moving a proof. Give a changed assertion a new ID if a
reader following an old citation would otherwise find a different claim.
Use `proved` for the statement with its displayed hypotheses, `finite` for
an external finite check, `informal` for arguments outside the checked
library, `external` for imported mathematical knowledge still to be proved
or supplied, and `open` for a question.

The reading map is editorial. The checked upstream list is computed from
the transitive local constants of the elaborated declaration, including
its type. It may pass through unnamed helpers or use a more general lemma
than a related registry entry. `definition` shows the source range reported
by Lean. The statement printed by `show` comes from the environment.
Follow names to inspect definitions, including any arithmetic choices.
Only a clean Lean tree gets revision links. The links name the local
checkout's commit and work on GitHub once that commit is published.

```sh
python3 tools/claims.py json > /tmp/doors-claims.json
python3 tools/claims.py index > /tmp/doors-claims.md
python3 tools/claims.py tex > /tmp/doors-claims.tex
```

The Markdown index includes the checked types. With `hyperref`, input the
generated TeX file and use `\DoorsClaim{REC-003}`. Only checked claims get
source macros. Generate from the revision the reader should inspect.

## Objects and conventions

All module paths below are relative to [lean/Doors](../lean/Doors).

* [Walk/Basic](../lean/Doors/Walk/Basic.lean) keeps a turn word, the
  room list and the exit distinct. The entrance (0,−1) is occupied before
  arrival at (0,0). Each letter turns and takes a unit step. The last letter
  takes the walker outside. The entire path including both gates has no
  repetitions. Thus `LLL` fails. REV-009 and REV-017 connect this executable
  trace to alternating axes, unit steps, initial registration and legality.
* [Geometry/Room](../lean/Doors/Geometry/Room.lean) uses integer centers,
  closed unit squares, and real centers and squared radii for disks.
  `far` is the squared distance to the farthest corner. GEO-007 and
  GEO-008 identify its sublevel predicate with coverage of the entire
  square and coverage of its four corners.
* [Geometry/Disk](../lean/Doors/Geometry/Disk.lean) minimizes a continuous
  finite maximum on a compact box large enough to contain every improving
  center (GEO-003). A midpoint improvement proves uniqueness (GEO-001).
  Bounds on each coordinate, redundancy and contact are independent of
  the algorithm that found a candidate. [Support](../lean/Doors/Geometry/Support.lean)
  proves convex-hull containment, the general boundary certificate and the
  diameter special case (GEO-010, GEO-006, GEO-009). [Slack](../lean/Doors/Geometry/Slack.lean)
  gives interpolation, vertical cost and the shifted-room test
  (GEO-002, GEO-011, GEO-012).
* [Observation/History](../lean/Doors/Observation/History.lean) records
  nonempty prefixes in arrival order. Neither gate contributes. Reverse
  reports use the reversed **room list in the same frame**. REV-008 relates
  this to executing the reversed word and registering it. A visit mask
  removes inputs before every appraisal, preserving time slots. Empty
  obligations return `none`. An empty list's default `minimumDisk` has
  no minimum guarantee and is never used as an empty report.
* Public visit numbers begin at 1. Lean list indices and message indices
  begin at 0. A reported disk consists only of center and squared radius.
  The support used to justify a report can vary even when the disk agrees.

## Two routes to a decoding theorem

**Omit a room.** [CAN-000](../lean/Doors/Results/Cantor.lean) packages the
4N + 22 family. [CantorBlocks](../lean/Doors/Construction/CantorBlocks.lean)
gives both the turn word and coordinates. CAN-018 checks their agreement.
The detours start at x = 4 + 2j and true means upstairs. In
[CantorHistory](../lean/Doors/Construction/CantorHistory.lean), diameter
witnesses control the first three visits of a block. The common rooms
then have enough slack to contain either detour. Reflection gives the
reverse result. CAN-001 and CAN-007 include the end caps.

CAN-002 proves 2(Y − 1) equals bit j at visit 13 + 4j and the following
two visits when room 1 is excluded from every appraisal. CAN-011 decodes
from the modified reports. CAN-017 proves that applying *any* fixed
function to the two original histories still cannot distinguish the
messages. This includes erasing a report. [CantorStream](../lean/Doors/Construction/CantorStream.lean)
uses coherent legal prefixes, a constant full stream, a left inverse for
omission and finite prefix moduli in both directions (CAN-005, CAN-012
through CAN-014, CAN-016). There is no final disk at infinity.

**Keep every room and change the observation.** The following route
through [the construction](RECOVERY.md) separates five obligations.

1. [FlagWord](../lean/Doors/Construction/FlagWord.lean) gives coordinates
   for the 29-room approach, 14-room blocks, 14-room bridges and the
   return. [Walk/Flag](../lean/Doors/Walk/Flag.lean) executes the independently
   concatenated turns through the exit (REC-009). REC-001 and REC-008
   include legality and length. The origin stays fixed. Subtract one from
   each x coordinate in the drawing proof. For h = 14 + 8j the two variable
   rooms are at h−2 and h−1, the disk center is (h/2−1,3), and **true means
   downstairs**. The exit before padding is (1,−3).
2. [Frame](../lean/Doors/Construction/Frame.lean) isolates one patch after
   40 + 28j rooms. The diameter fixes the minimum disk through the rejoin.
   The first variable room is interior. Only the second can make the
   optional contact (REC-015, REC-016, REC-024, REC-025).
   [Hidden](../lean/Doors/Construction/Hidden.lean) supplies separate
   forward and reverse anchor pairs. Recompute a minimum for the common
   rooms at each later prefix and use slack to insert covered rooms
   (REC-022, REC-023). [Histories](../lean/Doors/Construction/Histories.lean)
   lifts a single replacement to all messages (REC-021, REC-002). No
   nesting of successive disks is required.
3. [Rim](../lean/Doors/Observation/Rim.lean) and
   [geometric recovery](../lean/Doors/Observation/Recovery.lean) work
   without binary arithmetic. REC-006 gives the bit at visit 42 + 28j.
   REC-014 is the conditional decoding lemma. A different instrument
   with the same observation can use it.
4. ARI-002 and ARI-005 below discharge the arithmetic obligation. REC-013
   guarantees success, REC-010 proves the arithmetic sample, and REC-011
   excludes every other location as a source of differences. REC-003
   reads after checking all four corners and clears before the next room.
   The initial flag is clear. A skipped room publishes false. REC-012
   and REC-004 prove that a flag left set first fires at visit 6 and
   conceals all the bits. For unrestricted Boolean inputs there are
   exactly n + 1 sticky histories at length n (REC-029, REC-030).
5. [Capacity](../lean/Doors/Results/Capacity.lean) counts paths using
   injectivity. With at least two bits, REC-017 allows any finite padding
   if N is public. REC-005 takes N = ⌊(rooms − 30)/44⌋ and the remainder
   as padding for every length ≥ 118. One Boolean per room bounds any
   fixed-length injective code by the room count (REC-031). The best
   rate remains open (REC-007).

## The verifier and its limits

The appraiser supplies an exact real disk. The verifier checks containment
of the **new square** in that disk. Computing the minimum disk, verifying a
candidate minimum and verifying the four new corners are separate tasks.

| Module | What to inspect |
|---|---|
| [Arithmetic/Binary](../lean/Doors/Arithmetic/Binary.lean) | `Fits`, `down` and `up`. Rounding produces representable values and is tight even against finer dyadic competitors (ARI-012, ARI-013). |
| [Arithmetic/Outward](../lean/Doors/Arithmetic/Outward.lean) | Outward operations preserve containment. `compareBounds` certifies strict order or equal singletons. Overlap can be unresolved. Inverted intervals fail (ARI-001). |
| [Arithmetic/Corner](../lean/Doors/Arithmetic/Corner.lean) | `distanceBounds` converts each coordinate separately, subtracts twice, multiplies each interval by itself using all endpoint products, then adds. `verifyAt` retries only on an unresolved comparison using the original inputs (ARI-011). |
| [Arithmetic/Retry](../lean/Doors/Arithmetic/Retry.lean) | `verify_eq` proves the corner criterion including first-pass and doubled-precision success (ARI-002). See ARI-021 for an outside corner. |
| [Observation/Diagnostic](../lean/Doors/Observation/Diagnostic.lean) | `verifyRoom` checks SW, NW, SE, NE in order. `retryFlags_eq` derives its premises from minimum disks of prefixes starting at the origin (ARI-005). |
| [Observation/Certified](../lean/Doors/Observation/Certified.lean) | Executable rational eligibility and the correspondence of `checkedFlags` to `retryFlags` given checked reports (ARI-016, ARI-017). |

The binary model has unbounded exponents and integer significands. Coordinates
are measured in half units and squared quantities in quarter units. Multiplying
by a power of two shifts the exponent without consuming a significant bit.
All exact operands to each rounding in this calculation are integral in
the corresponding units. Where a value is already representable the two
endpoints coincide. Otherwise `shift` computes the number of low bits to
discard. This models the specific sequence of directed operations, including
the dependency loss of multiplying an interval by itself.

For an integral center and R² = m + ½, take p = max(2, 1 + ⌊log₂ m⌋)
with the implementation's zero case p = 2. Odd doubled corner differences
give 4D ≡ 2 modulo 8. A boundary corner forces m even. Thus the strict
test D < m+1 checks the closed disk exactly. The origin bound, oddness,
even m and **containment** are visible in ARI-002. A strict interior corner
has D ≤ m−3/2. The proof treats small m separately and bounds upward
errors so the first test still certifies less. A rim value for m ≥ 2
forces overlap at p. At 2p all required values fit. Initialization
(m = 0) succeeds immediately. ARI-007 also gives success at p+2.

`retryFlags` uses classical choice to extract eligible parameters from an
arbitrary real disk. [Geometry/Rational](../lean/Doors/Geometry/Rational.lean)
provides an executable alternative for supplied certificates. A candidate
lists rational coordinates, squared radius and two opposite or three
surrounding boundary corners. The checker rejects zero denominators, checks
all corners, verifies membership and the support condition, and repeats
for every prefix. GEO-013 and GEO-014 prove soundness against arbitrary
real competitors. **REC-028** composes this algorithm with the decoder
for any accepted trace. It assumes acceptance, whereas REC-000 needs no
witness files or algorithm for finding support.

Lean's core dyadic operations for a prescribed number of fractional places
do not by themselves specify this varying significand grid. We considered
a broader [Flocq-style library for Lean](https://github.com/Beneficial-AI-Foundation/FloatSpec).
The direct proof uses only Lean and Mathlib and keeps exponent limits,
NaNs, subnormals, compiler behavior and interval-library internals outside
its scope. See [the gap log](PROOF-GAPS.md) for the boundary with Julia.

## Related results

| Source | Checked here | Remaining scope |
|---|---|---|
| [Reversal](REVERSAL.md) | Involution and registration. The interior count cancels, only gate terms remain, and no valid arrival fails. The discrepancy bound 2 is attained precisely from length 11 onward (REV-001, REV-002, REV-005–009, REV-014). Revisions, new contacts and squared motion are REV-003, REV-015 and REV-016. | The asymptotic settlement gaps, linear revision example and decision symmetry question have separate statuses (REV-004, REV-018, REV-019). |
| [Knowledge](../lean/Doors/Walk/Knowledge.lean) | With the total length known, certification is settlement plus predictability. Two four-letter examples separate those predicates. A 17-room example leaves the final center and returns to it (REV-010–013). | The full disk and its center have different persistence properties. These examples give no extremal bound. |
| [Cantor](CANTOR.md) | In addition to CAN-000, the Euclidean disk centers of a legal adjustable hallway have taxicab excess equal to the false count forward and true count backward (CAN-004, CAN-015, CAN-019). | The 26-room minimality census, other omissions, windows and adaptive policies are recorded at CAN-003, CAN-006, CAN-020–022. |
| [Pooling](SENSING.md) | The 24 counters recover all supports of size at most two. The two specified triples collide (SEN-001, SEN-002), starting from the omitted transcripts. | Further pooling designs and noise experiments remain outside the library. |
| [Diagnostics](DIAGNOSTICS.md) | ARI-003 proves the binomial count with the same ordered inputs, partial sums and exact final sum for outward-growing addition trees. ARI-018 and ARI-019 supply the actual detour inputs. ARI-014 and ARI-015 give four precision rows and loss of the bit under counting. | The list of exceptional indices and shared lengths (ARI-009, ARI-010) assumes ARI-004 explicitly. The arithmetic table itself and REC-000 are independent of that classification. |
| [Certificates](CERTIFICATES.md) | CRT-001–009 separate exact containment from the acceptance of approximate bounds. CRT-010–015 prove the projection theorem, including its converse and counts. | Only the explicit closed-rule exception list (CRT-019) takes the Beukers bound CRT-018 as a premise. The obstruction and finite elimination are checked (CRT-016, CRT-017). |
| [Julia](JULIA.md) | The corner calculation above has a mathematical model and a tested correspondence. | Slab thresholds, transcendental targets, strip calculations and general refinement are still experimental or informal (JUL-001, JUL-002). |

## Reproduction and trust

Install the pinned Julia environment as in [JULIA.md](JULIA.md). Run
from the repository root. `JULIA` may name a specific executable.

```sh
tools/check_formalization.sh
python3 -m unittest discover -s tests
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/test/runtests.jl
```

The first command builds `Doors`, audits it, runs `leanchecker Doors`
with one worker and checks all three portable implementations. Replay
uses Lean's kernel with imported dependencies. It is an additional check
of compiled declarations using the same trusted kernel. A full rebuild
can start from a fresh checkout with cached **dependency** artifacts.

* [Inspect.lean](../lean/Inspect.lean) reads imported declarations,
  source ranges, types, constants and `Lean.collectAxioms`. It lives outside
  the library. [claims.py](../tools/claims.py) checks the pins, local module
  inventory, forbidden trust extensions, all registered theorem names,
  files, IDs and reading-map dependencies. Every public theorem in
  `Doors.Results` must have an entry. Auxiliary lemmas can stay unnumbered.
  The transitive axiom check covers every imported Doors declaration.
  The only allowed foundations are `propext`, `Classical.choice` and
  `Quot.sound`. A conditional theorem can use these alone while still
  needing an explicit mathematical hypothesis. Read the type.
* [Portable cases](../tests/lean-cases.json) store both gates, room
  coordinates, forward and registered reverse reports, doubled support
  corners and the forward diagnostic trace. Rationals are numerator and
  denominator pairs. A skipped visit has zero corner lists. Eligible
  visits have four, with each attempt stored as [precision, 4·lower,
  4·upper] in integer units. The cutoff m+1 is exactly representable
  here. `flags` records the read-and-clear bits, `sticky` their running
  OR and `wide` a fresh experiment with two additional bits before the
  minimum precision clamp. In the certificate replay, the distinct wide
  cut uses the original precision. Lean and Julia also apply the closed
  and wide cuts to Python’s recorded upper endpoints, and check the
  one-round controls. Cantor cases also carry the reports for
  retained rooms starting at visit 2.
* [cases.py](../tools/cases.py) independently rebuilds exact geometry
  and rounds rational endpoints in Python. It checks the flag vectors
  embedded in [the illustration](figures/recovery.svg). [Julia](../julia/lean_cases.jl)
  reruns the experimental apparatus and extracts interval endpoints.
  [Lean](../lean/Doors/Examples/Cases.lean) checks the supplied supports
  and computes the flags. The twelve cases include the reserved entrance
  collision, initialization, reversal, a pair of 13-room forks, and
  indistinguishable pairs of lengths 26, 74 and 118.
* `python3 tools/cases.py` compares with the committed fixture.
  `--python-only` needs only the standard library. `--write` deliberately
  regenerates the fixture before comparing the other witnesses. The
  parser, exporter and external programs establish agreement on examples.
  None is an oracle for a proof. The checked library does not import
  `Doors.Examples` or use `native_decide`.
