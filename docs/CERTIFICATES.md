# Which certificate did you ask for?

At visit 70 on the walk encoding `11`, the largest exact squared distance
to a new corner is 144½. The disk has squared radius 144½. The two
outward calculations give **146** and **144½**. Save those two bounds.

* Ask for an upper bound strictly below 145. The second pass is needed.
* Accept equality at 145. The second pass is still needed.
* Accept an upper bound of 146. The first pass suffices.

All three rules certify the same fact. No corner lies outside the disk.
Why is 146 enough? A squared distance above 144½ would have to be at
least **146½**.

Now rewind to visit 42. The analogous pair is **69**, **68½**. Here
accepting equality at 69 changes which pass is needed. The two visits
separate all three rules.

| Visit on `11` | p | m | Upper at p | Upper at 2p | Strict flag | Closed flag | Wide flag |
|---|---:|---:|---:|---:|---:|---:|---:|
| 42 | 7 | 68 | 69 | 68½ | 1 | 0 | 0 |
| 70 | 8 | 144 | 146 | 144½ | 1 | 1 | 0 |

On `00` the corresponding first bounds are 59 and 136. All six flags
are zero. The [complete histories of exact disks](RECOVERY.md) coincide
for all four messages, separately from both ends.

## Freeze the calculation

Use the [44N + 30 family](RECOVERY.md) with positive N. For **each**
walk, keep the input coordinates, disk reports, precision schedule and
arithmetic fixed while varying the acceptance rule. Bounds can differ
between walks. At every eligible arrival, compute both interval passes
for all four corners unconditionally. Save their upper endpoints. Any
number of rules can now be applied to the same record.

The verifier records which pass first suffices to prove containment.
The reader gets one Boolean per forward arrival. A one means at least
one corner needed the second pass. Skips record zero. Failure produces
no bit. The reader never gets a bound, a corner label, a clock or a disk.
Here a retry describes sufficiency of evidence. The replay spends exactly
the same arithmetic work on each eligible corner under all three rules.
The strict replay reproduces the original adaptive verifier's bits
(CRT-009). All three give a bit at every arrival (CRT-008).

The proposition concerns containment of the new square, conditional on
Cantor's exact minimum disk. Checking its minimality is a separate task.

## Three cuts in one gap

Eligibility requires an integral center and squared radius m + ½. Write D
for an exact corner distance squared. The two half-integer displacements
give D ∈ 2ℤ + ½. Some room corner lies on the rim, so m is even.
The last inside value is m + ½ and the next outside value is m + 2½.
Each of the following tests on D is equivalent to D ≤ m + ½. Applied
to an **upper bound** U ≥ D each is sufficient (CRT-001, CRT-002).

| Rule | Accept when |
|---|---|
| Strict | U < m + 1 |
| Closed | U ≤ m + 1 |
| Wide | U ≤ m + 2 |

Use p = max(2, bit length of m) significant binary bits and sufficient
exponent range. Convert coordinates separately, subtract, multiply each
difference by itself and add, rounding outwards at every step. Start
again from the original inputs at 2p. In the entrance frame the origin
belongs to every prefix. This supplies the coordinate bound needed for
the second pass to succeed even under the strict rule.

**Exhaustion (CRT-003).** At m ≥ 2, any downward-closed test of U alone
that accepts the last inside value and rejects the next outside value
agrees on the p-bit grid with one of these three tests. Indeed, the
spacing at m is one, and can only increase above it. Only m+1 and m+2
can intervene. A downward-closed test accepts neither, just the first,
or both. Lean expresses bounds in quarter units. Initialization at m = 0
succeeds exactly. This classification leaves open tests using e.g. the
lower endpoint or the individual products.

**Contact (CRT-004, CRT-005).** Consider a contained corner with
displacements a and b in this frame. Assume p ≥ 4.

* Strict retries precisely on the rim.
* Closed retries precisely when the corner is on the rim **and**
  max(a²,b²) ≥ 2^(p−1).
* Wide always succeeds at the first pass.

At these precisions coordinate conversion and subtraction are exact.
Each squared component has fractional part ¼. Below 2^(p−1) the upward
rounding costs at most ¼. At or above that boundary it costs ¾.
With two small components the sum before the final rounding is at most
m+1. With a large component on the rim it exceeds m+1. It never exceeds
m+2. Both cutoffs are representable since m is even. Strict already
accepts all interior corners by the [rim criterion](RECOVERY.md).

The size condition matters. The collection of rooms centered at (0,0)
and (2,0) has minimum disk ((1,0), 5/2). At the second room the first
upper bound is 6. Even wide retries. These centers cannot be consecutive
rooms of a Doors walk. Julia exhausts alternating simple prefixes inside
candidate disks for m = 2, 4, 6 including the reserved entrance rule.
It found no wide retry among the 12 qualifying prefixes. The projection
proof needs the component calculation only at message visits, where
p ≥ 7. Elsewhere we only need agreement **between messages**.

## The complete transcript is a projection

A policy f chooses one of the three tests as a fixed function of m,
shared by all messages. It may be constant. Index a message from j = 0.
At visit 42 + 28j put

```text
u = 7 + 4j                 center = (u−1, 3)
m = u² + u + 12            arriving room = (2u−1, 2−2·bit[j]).
```

These are entrance coordinates. For a one, only the southeast corner
touches, with squared components u² + u + ¼ and 12¼. For a zero, all
corners are interior. The public keep decision K(j) is therefore

| f(m) | K(j) |
|---|---|
| Strict | 1 |
| Closed | 1 if u² + u ≥ 2^(p−1), otherwise 0 |
| Wide | 0 |

**Theorem (CRT-010 through CRT-015).** At that visit the bit sent is
`bit[j] AND K(j)`. Two equal-length messages give identical complete
forward flag histories if and only if they agree on all retained
positions. For k kept positions among N there are exactly **2ᵏ**
different histories, each compatible with **2^(N−k)** messages.

To see why no other visit can leak a bit, change one coordinate.
The only other room that moves is the first room of its patch. Both
alternatives are strictly interior and pass even the strict rule.
At all other arrivals the current room and exact disk are identical,
so both passes and the policy agree. Replace coordinates one at a time.
Counting now amounts to assigning the kept and the forgotten positions
independently. The theorem covers full records including any retries
shared by all the walks.

**Conversely, every subset occurs.** Choose a public Boolean function
g on natural numbers and recover a candidate address from the radius.

```text
j(m) = max(0, floor(sqrt(max(0, m−12))) − 7) div 4
f(m) = strict if g(j(m)), wide otherwise
```

At a write we have u² ≤ m−12 < (u+1)², so the address is exactly j.
Other visits may reuse it harmlessly. One policy works at every length.
The verifier can use integer square root. Neither m nor the address
needs to reach the reader. For example a selector `101` applied to
three-bit messages puts `101` and `111` in the same class and separates
both from `100`. The full transcript has four possible values.

This converse allows a policy chosen with knowledge of the family.
The cost of specifying a selector is separate from the bits conveyed by
a particular walk. We allow no access to hidden bits or previous flags
when choosing a rule. A noncomputable subset has a mathematical selector
only. A program needs a computable selector or a supplied finite mask.
The result classifies the partitions realized by this experiment.
In particular, no policy in this class reveals just the parity of two
unknown bits. Revealing either one distinguishes two messages of equal
parity. Revealing neither cannot distinguish the two parities.

## Does the closed rule ever miss another bit?

**Unconditional reduction (CRT-016, CRT-017).** At j = 0 we get
56 < 64 and lose the first bit. If a bit is lost, the power B = 2^(p−1)
lies in (u² + u, u² + u + 12]. Since u ≡ 3 mod 4 and B is divisible
by four, B − (u² + u) can only be 4, 8 or 12. Put x = 2u + 1. Then

```text
x² + d = 2^(p+1),    d ∈ {15, 31, 47}.
```

For j > 0 we have x ≥ 23. Lean checks all exponents below 30 using
integer square root and kernel reduction. There is no such x. Any
further erasure would require p+1 ≥ 30.

**With external number theory (CRT-018, CRT-019).** Corollary 2 of
F. Beukers, [On the generalized Ramanujan–Nagell equation I](https://matwbn.icm.edu.pl/ksiazki/aa/aa38/aa3844.pdf#page=7)
(1981), bounds the exponent n in x² − D = 2ⁿ by n < 18 + 2 log₂ |D|
for 0 < |D| < 2⁹⁶. Take D = −d. Since d < 64, n < 30. Thus **only
the first bit disappears**. Lean takes this small consequence of
Beukers as the explicit premise `BeukersBound`. The projection,
its converse, the counts and the original [recovery theorem](RECOVERY.md)
have no such premise.

## What if we round just once?

This changes the arithmetic. Keep **the same p**. Form D exactly, then
round it upward once. At initialization D = ½ is representable. On a
later rim contact D = m + ½ rounds to exactly m+1. An interior D is
at most m − 1½ and rounds to at most m. At doubled precision D is
representable. The strict rule therefore reproduces the original flag
exactly (CRT-006). The closed rule never retries (CRT-007).

| Arithmetic | Strict histories | Closed histories | Wide histories |
|---|---:|---:|---:|
| Outward after each operation | 2ᴺ | 2^(N−1) | 1 |
| Exact D, round up once per precision | 2ᴺ | 1 | 1 |

Only the top middle entry uses the external bound. At visit 70 the
one-round first upper bound is 145, where the interval expression
gave 146. Intermediate rounding matters for closed recovery. Strict
recovery survives even without it. Comparing exact D directly would
leave no rounding uncertainty at all.

The earlier [Cantor detour experiment](DIAGNOSTICS.md) reads four
ordered corner bits and varies precision. Its one-round control at
**p+1** represents a rim value exactly. That experiment answers a
different question from reading one room bit at p.

## Reproduce

From the repository root, with the [pinned projects](FORMALIZATION.md)
available, inspect the statements and run the independent Python model.

```sh
python3 tools/claims.py show CRT-012
python3 tools/claims.py show CRT-013
python3 tools/claims.py show CRT-014
python3 tools/claims.py show CRT-019
python3 -m python.examples.certificate_compare
python3 -m unittest python.tests.test_certificate_compare
```

Python enumerates all messages of lengths one through three for the
table. The individual write check spans 4,096 addresses. These are
finite tests. The [Lean interface](../lean/Doors/Results/Certificates.lean)
gives the all-length statements.

Try two selectors on one frozen record in
`julia +1.13.5 --project=julia --startup-file=no --threads=1`.

```julia
using Doors
trace = certificate_trace(place(flag_word([1,1,1])))
trace[70]                     # inspect the evidence
address(m) = max(0, isqrt(max(0, m-12))-7) ÷ 4
for mask in ([1,0,1], [0,1,0])
    flags = certificate_flags(trace) do m
        j = address(m)
        j < length(mask) && mask[j+1] == 1 ? :strict : :wide
    end
    @show decode_flags(flags) # masked word, zeros at unobserved positions
end
```

Use a pure function of m. Julia permits a callback with private state,
which exceeds the theorem's scope. The [Julia tests](../julia/test/recovery.jl)
try every three-bit mask against every three-bit message, compare
complete histories and count each class. The [portable checks](FORMALIZATION.md#follow-a-claim)
reuse Python's recorded first upper bounds to test the three readings
in Julia and Lean. Their existing fixture field `wide` names an older
precision experiment with two extra bits. It is independent of the wide
cut here. Successful examples establish agreement on tested cases.
