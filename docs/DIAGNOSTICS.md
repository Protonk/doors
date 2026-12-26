# What survives a correct answer?

Give a reader the ordered list of 65 positive numbers to be added,
the precision, **every rounded sum** in the order produced, the exact
final answer and the number of inexact additions. There can still be
**1,832,624,140,942,590,534** different histories of which additions
were inexact. This attains the counting bound for 32 events in 64 places.

Now keep the program fixed and vary the walk. [Cantor](CANTOR.md) can
keep every room and report every disk correctly from both ends. Ask a
second computation to check that the newly arrived square fits. Every
check says yes. **Which corner needed a second attempt** can tell the
reader the whole message.

[Try the corner checks in a browser](figures/diagnostics.html) from a local
checkout. Or run the [Julia experiment](JULIA.md) from the repository root.

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/doors.jl diagnostics 1011001
```

The distinction between expression, arithmetic and evidence follows
[Kahan and Coonen (1982)](https://www.arithmazium.org/classroom/lib/Kahan_Coonen_The_Near_Orthogonality_of_Syntax_Semantics_and_Dignostics.pdf).
We vary the parentheses in the first experiment and the inputs in the
second. With all inputs, operations, evaluation order and arithmetic
specified, these computations are deterministic. The question concerns
what a reader given fewer observations can reconstruct.

## The same numbers after every addition

Consider this ordered list at three significant binary bits, rounding
each addition to nearest with ties to even.

```text
  ¾   5/4   4   1   1
            ↑
```

Start at 4. Each L adds the next unused term on the left, each R the
next on the right. The accumulated sum always covers one contiguous
interval of the list. These are different parenthesizations with the
same order of leaves. There are no halfway cases.

| Schedule | Parenthesization | Rounded values | Inexact at steps | Sticky flag after each step |
|---|---|---|---|---|
| LLRR | ((¾ + (5/4 + 4)) + 1) + 1 | 5, 6, 7, 8 | 1, 2 | 1111 |
| LRLR | (¾ + ((5/4 + 4) + 1)) + 1 | 5, 6, 7, 8 | 1, 3 | 1111 |
| LRRL | ¾ + (((5/4 + 4) + 1) + 1) | 5, 6, 7, 8 | 1, 4 | 1111 |

An event means the rounded value differs from the exact sum of the
two **actual operands** of this addition. A sticky flag starts clear
and stays set after the first event. The table gives three of the six
schedules. All six finish at the exact sum. Some intermediate additions
are inexact even though the value delivered at every step is correctly
rounded for that operation. We withhold the operand addresses and tree.

### Counting theorem

Use precision P ≥ 3, with adequate exponent range. Let A = 2^(P−1).
Take l even, r nonnegative and 0 < n = l+r ≤ A. The inputs in order are

```text
(¾, 5/4) repeated l/2 times,   A,   r copies of 1.
```

Every schedule with l left and r right additions reports **A+1 through
A+n**. Indeed, the spacing from A to 2A is one. Starting from A+i,
adding any of the three terms rounds to A+i+1. The conclusion also
holds at 2A, where spacing increases on the high side. A right addition
is exact. Successive left additions have rounding errors −¼, +¼,
repeating in that order however many right steps intervene. They
cancel, and the exact sum of the original inputs is A+n.

Thus **every** binary event history with l ones occurs, exactly once.
There are C(n,l) = n!/(l!r!) of them. With l = r = 32, P = 7 this gives
the opening number, enough to encode 60 whole bits. With n a multiple
of four and l = n/2, the largest binomial coefficient is at least
2ⁿ/(n+1) by averaging. The number of hidden bits per addition approaches
one as the available precision grows. At fixed P one can repeat blocks
independently. A balanced tree combining a power of two equal block
sums uses only exact doublings, giving a single correct final sum,
subject to exponent range.

A final sticky flag is constant when l > 0. Reading it after every step
reveals exactly the first left position k, leaving C(n−k,l−1) choices.
Reading **and clearing** after each step recovers the schedule. Our
[implementation](../julia/src/Diagnostics.jl) uses BigFloat additions
and reconstructs events by exact rational subtraction. It makes no
assumption about access to a processor's flags.

```julia
using Doors
a = addition_trace("LR"^32; bits=7)
b = addition_trace("L"^32 * "R"^32; bits=7)
@assert a.inputs == b.inputs && a.values == b.values == 65:128
@assert count(a.inexact) == count(b.inexact) == 32
@assert a.inexact != b.inexact
binomial(big(64),32)
```

**Legal walks too.** The general bound above ranges over parentheses.
Many schedules would collide as walks. For a legal subset, take Cantor's
N-bit [message family](CANTOR.md#a-message-of-arbitrary-length).
The word starts with `RLLRRLRRLRL`, uses `RLLR` for 0 and `LRRL` for 1,
and ends with `LRLRRLRRLLR`. Thus l = 2N+10 and r = 2N+12. Even the
first left position is fixed. For these 2ᴺ words the inputs, rounded
values, sticky history, and both exact disk histories all agree. The
event record recovers the word because we explicitly use its turns to
choose the tree. The next experiment has no such scheduling instruction.

## A fixed calculation on different walks

Cantor continues to use [exact rational geometry](../julia/src/Disk.jl).
We **add** a verifier with a fixed corner order. The retries belong to
that verifier. They are observable only if we give them to the reader.

Number detours i = 1,…,N. At arrival k = 13+4(i−1), set t = i+1.
The [disk proof](CANTOR.md#disk-proof-for-every-visit) gives

```text
new room center     (2t, 2b)       b = 0 or 1
disk center         (t, 1)
squared radius      m + ½          m = t² + t + 2
```

For an integral center, each squared distance D to a grid corner is
an integer plus ½. Thus the **exact** closed disk check D ≤ m+½ is
equivalent to D < m+1. No square gains an allowance. Checking all
corners suffices by convexity. This checks containment of the arrival,
without attempting to re-establish minimality of the whole disk.

Let p be the binary digit count of m, obtained from the public disk.
Start at q significant bits. Convert each coordinate separately to an
outward interval. Subtract the center, square the two differences
separately, add, and compare to the interval for m+1. The first pass
succeeds when the upper bound on D is strictly below the lower bound
on m+1. If undecided, [certify](../julia/src/Arithmetic.jl) rebuilds
everything from the exact coordinates at 2q. No intermediate is reused.

At visit 13, m = 8 and p = 4. The cutoff is 9. On the lower detour,
the first upper bounds in SW, NW, SE, NE order are 4½, 2½, 9, 7.
On the upper detour they are 2½, 4½, 7, 9. The comparison touching
9 needs a second attempt. Its true squared distance is 8½.

| Start | Lower attempts | Upper attempts | What one reader learns |
|---|---|---|---|
| p−1 | 1122 | 1122 | Only detour 2 differs, with 2122 versus 1222 |
| p | 1121 | 1112 | Everything |
| p+1 | 1121 | 1112 | Except at detours 1, 4 and 89, where both give 1111 |
| p+2 | 1111 | 1111 | Nothing |

In every row the four final comparisons are `Less`. The number of
attempts **per room** is independent of the bit. The order matters.
At p even the single yes/no question “Did the NE check retry?” suffices.
For uniform messages, the p transcript recovers exactly N bits. The
disk histories, final comparison results and retry totals together
recover zero. This counts information under the family promise, with
no runtime or storage claim.

### Why the table holds

Use binary arithmetic with sufficient exponent range and outward
rounding after each displayed operation. Write B = 2^(p−1), so
B ≤ m < 2B. As m is even, m+1 < 2B. The two horizontal squares are

```text
east     (t+½)² = m − 7/4
west     (t−½)² = m − 7/4 − 2t.
```

The vertical squares are ¼ and 9/4. The bit interchanges their positions.
At p bits all coordinates and differences are representable. For example
4t+1 < 2B for t ≥ 2, by direct check at 2 and 4t+1 ≤ m thereafter.

* **p.** Spacing on [B,2B) is one. The east square rounds upward
  to at most m−1. Adding ¼ rounds upward to at most m. The far
  east corner has true D = m+½, so its upper bound is at least m+1.
  Both west corners pass, since their true D is at most m+½−2t
  and rounding the square and sum adds less than two in total.
  The vertical squares and cutoff are exact.
* **p+1.** Only the far east corner can still need a retry. If m > B,
  the east square lies above B and rounds upward to m−3/2.
  Adding 9/4 gives m+¾, rounding up to m+1. If m = B, the square
  lies just below B, where spacing is ¼. It is exact, so the final
  upper bound is m+½ and the test passes.
* **p+2.** Spacing is at most ¼ throughout the calculation.
  Every operation is exact. Since p ≥ 4, doubling even p−1 bits
  reaches at least p+2. This proves termination in at most two tries.
* **p−1.** The cutoff rounds down to m. For t ≥ 5 all coordinates
  fit, since 4t+1 < B (check 5 through 7 directly, then use B > m/2).
  The east square rounds up to m if m > B and to m−1 if m = B.
  Even adding ¼ then rounds up to at least m. Both east tests retry.
  In the west the upper error is less than four, so both pass.
  For t = 2, 3, 4 the lower detour's upper bounds are respectively
  (5,3,14,12), (14,12,20,20), (16,14,30,28), against lower cutoffs
  8, 14, 22. Reflection swaps north and south. This gives the
  single exception at t = 3.

The evaluation order matters here too. Form D exactly first and convert
it only once at p+1. Every half-integer fits at that precision. The
entire p+1 retry signal disappears. An implementation taking that route
would agree on every containment decision.

### Why detour 89 is the last exception

The p+1 exception m = B says

```text
(2t+1)² + 7 = 4m = 2^(p+1).
```

By the **Ramanujan–Nagell theorem**, the positive values of 2t+1 solving
this equation are 1, 3, 5, 11 and 181. See [Mordell's proof, p. 455](https://projecteuclid.org/journals/arkiv-for-matematik/volume-4/issue-5/The-diophantine-equation-2nx27/10.1007/BF02591625.pdf#page=1).
Here t ≥ 2, leaving t = 2, 5, 90. This proves the complete list
E = {1,4,89} of erased positions, with one-based numbering.

For the reverse pass reflect x to 2N+7−x **in exact arithmetic before
converting coordinates**. The reversed rooms then form the same family
with reversed bits. A position i is missing from both p+1 readings
precisely when i and N+1−i both belong to E. Thus the only lengths with
any ambiguity are the pair sums of E minus one.

| N in detours | Positions missing from both readers | Compatible messages per transcript |
|---|---|---:|
| 1 | 1 | 2 |
| 4 | 1, 4 | 4 |
| 7 | 4 | 2 |
| 89 | 1, 89 | 4 |
| 92 | 4, 89 | 4 |
| 177 | 89 | 2 |
| All other positive lengths | None | 1 |

For example, at N = 7 the two readings of `1011001` are `?01?001` and
`101?00?` in the original bit order. Flip only the fourth bit. Both
records survive unchanged. Add an eighth detour and the reverse reader
now sees the fourth bit.

## Can we safely publish just a count?

On the message family, discarding the order of the four attempt counts
removes the signal. Here is a **shortest counterexample** to that rule
on general walks with the same forward disk history. Start at p.

| Walk | Last room | Attempts | Total |
|---|---|---|---:|
| `RLRLRLLRLLRLL` | (0,2) | 1111 | 4 |
| `RLRLRLLRLLRRL` | (0,4) | 1211 | 5 |

The first twelve rooms coincide. Rooms 1 and 9 already supply opposite
corners (−½,−½) and (5/2,9/2) of the disk centered at (1,2) with R² = 17/2.
All twelve rooms fit. The two last squares fit too, with squared
distances (5,5,1,1)/2 and (9,17,5,13)/2. Only the second route puts a
corner on the rim. At four bits its NW check touches the cutoff of 9.
Even the one-bit report “any retries on this arrival?” distinguishes
the walks. The [finite fork lemma](CANTOR.md#minimality-by-a-small-exhaustive-lemma)
rules out different ordered rooms with equal forward disk histories
before visit 13. Exit-only differences cannot change this check.

## Checks and a next question

The [tests](../julia/test/diagnostics.jl) enumerate balanced schedules
of lengths 4, 8 and 12, all messages of lengths 1 through 4, and both
detours at each t from 2 through 256 for all four starting precisions.
They also use actual walks at all six exceptional lengths and at 8
and 178. The browser independently rounds the upper distance bounds
and the lower cutoff using a quarter-unit grid over its limited range.
Use the following to run just the Julia checks.

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 -e 'using Doors, Test; include("julia/test/diagnostics.jl")'
```

**Open.** How many bits can a single “any retries?” flag per arrival
recover when both full disk histories agree? Use the same p-bit filter
on arrivals with integral disk center and half-integer squared radius,
and skip other arrivals by a public rule. The 13-room example separates
two forward histories of the computation. The long message construction
conceals every bit from the flag at its sampled visits. Can the flag
alone reveal a number of independent bits linear in walk length?
