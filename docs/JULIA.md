# Computing with Doors in Julia

The [Julia project](../julia/) runs independently of Python. Both languages
read the [portable cases](../tests/cases.json). Python remains the reference
for the original experiments, seeded samples, SVG drawings and browser page.

## Start here

Use Juliaup to install the version recorded in the manifest. If Juliaup
is installed in its default location but isn't on your path, run
`export PATH="$HOME/.juliaup/bin:$PATH"` in the current shell. From the
repository root, run

```sh
juliaup add 1.13.5
julia +1.13.5 --project=julia --startup-file=no --threads=1 -e 'import Pkg; Pkg.instantiate(); Pkg.test()'
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/doors.jl recover 1011001
```

The first installation downloads packages. The manifest records the
dependency versions. The examples use a single thread for reproducibility.
In Julia 1.13.5 the function form of `setprecision` used by `refine` scopes
precision to the current task and its children. Avoid the unscoped form
`setprecision(BigFloat, bits)` in shared sessions. It changes the process
default. A four-thread check of concurrent plans agreed with serial runs.
That check covers planning only.

## A comparison worth keeping exact

In the [slab construction](LIMIT.md) with height 7, the squared radius is
11833/4. The two nearest block centers are (±2, 3), in slab 0. Their
squared distance divided by the squared radius is t = 52/11833.
A block grows if its depth is at most the constant target. Growing one
adds 4(7 − 3) = 16 rooms. Without trimming, the three inputs give

| Target | Tall blocks | Rooms | Rooms using the original binary64 comparison |
|---|---:|---:|---:|
| t − 2⁻⁸⁰ | 0 | 1,992 | 2,024 |
| t | 2 | 2,024 | 2,024 |
| t + 2⁻⁸⁰ | 2 | 2,024 | 2,024 |

The three targets have the same Float64 representation. Increasing the
precision after that conversion cannot restore the original inputs.
Reproduce the last column with the Python reference.

```sh
python3 - <<'PY'
from fractions import Fraction
from python.doors_core.weave import weave
for i in (-1, 0, 1):
    g = Fraction(52, 11833) + Fraction(i, 2**80)
    print(len(weave(7, lambda x: float(g))[0]))
PY
```

## Other entry points

The [recovery experiment](RECOVERY.md) compares the two walks for
`1011001` and its complement. Replace `recover 1011001` in the command
above with any of these arguments.

| Arguments | Result |
|---|---|
| `threshold` | Three nearby targets and their exact room counts |
| `walk LLRLLRLLRLR` | Registered histories, gap areas and four fits |
| `cantor 1011001` | A word, two sequences of heights and the decoded bits |
| `diagnostics 1011001` | [Inexact additions and corner retries](DIAGNOSTICS.md) for the same walk |
| `search 9` | Closest thickness profile to 128 chords of the Mitchell target |
| `weave 15250 neighbors` | Uniform plan with least shift among neighboring feasible heights, and a worst-error enclosure |
| `solid 37920` | Exact outer diameter squared and covered concentric radius squared |

Search enumerates all valid words. Use small lengths. For a Julia session
omit the script and arguments, then try

```julia
using Doors
rooms = place("LLRRLRRLLR")
s = radial_strip(rooms)
supports(rooms, s.disk)
p = profile(s)
experiment(p, 8; T=Enclosure, joint=true)
target_fit(p, mitchell, 1024)
refine(() -> plan(7; n=3000); bits=8, maxbits=128).attempts
```

The last example retries the entire plan. At 8 bits the cutoff is uncertain.
Each attempt records its precision and the reason for a retry. Exhaustion
returns `value=nothing`. The CLI exits unsuccessfully in that case.

## Numerical contract

| Representation | Use |
|---|---|
| Int and Rational{BigInt} | Addressable grid paths, exact corners, disks, supports, gaps, angular order, wall coefficients, solid construction and rational block keys |
| Float64 | Fast exploratory estimates, including the default fitting and search APIs |
| BigFloat | Higher precision estimates under a scoped `setprecision` |
| IntervalArithmetic intervals over BigFloat (`Enclosure`) | Bounds and comparisons, the default for Mitchell construction and the CLI |

`decide(a,b)` returns `Less`, `Equal`, `Greater` or `Unresolved`. Exact finite
inputs use mathematical ordering. For intervals, disjoint bounds establish
strict order and coincident singletons establish equality. Overlap is
insufficient evidence of equality. Nonfinite results, invalid decorations,
unguaranteed intervals and bare floating-point estimates cannot certify a
comparison. The geometry requires finite values. An infinity produced by
a singularity or overflow therefore gives no order certificate.

```julia
t = 1 + 1//big(2)^80
certify(() -> (number(Enclosure, t), number(Enclosure, 1)); bits=32, maxbits=96)
```

The attempts at 32 and 64 bits are unresolved. At 96 bits the result is
`Greater`. Construct inputs inside the callback from exact data on every
attempt. A decimal literal such as 0.1 already involves rounding. Write
1//10 for a tenth. A caller supplying a custom target is responsible for
its interval extension and the supplied mean. A callback that discards
uncertainty or wraps a previously rounded value can invalidate its results.

- `plan(b, g)` accepts an exact constant g. Even in uniform mode the sign
  and ranking follow by comparing squared distances. The reported radial
  shift can still involve radicals. `length_plan(n, 1)` explicitly selects
  the solid disk. A rounded mean never dispatches to the solid construction.
- For the Mitchell function, `plan` proposes an order by lower endpoints.
  It verifies the decisions needed to select the blocks as described below.
  The audit refers to the chosen layout alone. It counts comparisons used
  to check the cutoff and stopping point in interval mode, adjacent checks
  in an exact or estimated ranking, or comparisons to zero without a
  prescribed length. A required comparison that cannot be decided throws
  `Indeterminate` for `refine` to retry.
- The strip sweep orders rational rays exactly. Fitting merges the wall and
  grid cuts in turns, handling axes and diagonals as exact eighths. The
  periodic normal equations use a tridiagonal solve and a rank-one update.
  `experiment` returns a constant, periodic line, corrected line and finer
  line in that order. Floating-point losses near cancellation can yield
  `nothing`. Interval fits enclose the nonnegative RMS. Overlapping fits
  can remain unresolved in `wins`. `nearest` requires a comparison with
  every competitor. The target is a polygonal interpolant for these RMS
  comparisons.
- `estimate_worst` estimates the supremum against the smooth Mitchell
  target and reports a direction. `bound_worst` encloses that supremum.
  It uses both sector limits, the actual closed-axis values and interval
  subdivision. A sample supplies a lower bound. An arc is discarded only
  when its upper bound lies within the requested absolute tolerance of
  that lower bound. The reported witness may be a one-sided limit.
  It need not locate a maximizer. A subdivision budget or precision limit
  can stop the calculation without an answer. A larger budget may be
  needed even after increasing precision.

## When extra precision cannot break a tie

Try the [two-peak example](UNIFORM.md) with a known mean of ½.

```julia
using Doors
p = length_plan(50000, two_peak; uniform=true)
rooms, disk = build(p)
length(door_word(rooms))
```

Here `two_peak(t) = cos²(2πt)`. A ray through (u,v) gives the exact
target g = u²/(u²+v²). Ordinary block scores g − d are rational, where d
is squared distance divided by squared radius. The uniform score is
√d − √c, with c = 1 − g. Ordering by d − c can give the wrong
answer when c varies.

**Exact comparison.** To compare two uniform scores, compare
√d₁ + √c₂ with √d₂ + √c₁. Squaring both nonnegative sides gives the
sign of r + √p − √q, where r = d₁ + c₂ − d₂ − c₁, p = 4d₁c₂ and
q = 4d₂c₁. Exchange the two scores and reverse the result if r is
negative. Squaring again reduces the comparison to 2r√p versus
q − r² − p. A negative right side settles it. Otherwise both sides
can be squared once more and compared as rationals. This proves mirror
ties as well as resolving strict inequalities. Equal scores retain
slab order and then local column order before reflection.

**General interval targets.** A callback such as `t -> two_peak(t)` supplies
only bounds, with no symbolic identity. Repeatedly increasing precision
can leave exactly equal scores overlapping forever. For a prescribed
length, propose a prefix S and put all other blocks in E. The following
two checks suffice.

1. Every block in S must precede every block in E. Compare the smallest
   selected lower bound with the largest excluded upper bound. Where
   they touch, the tie rule must also favor S. The implementation uses
   pairs (score, negative input index) in descending order.
2. Let the proposed untrimmed size be n + h. The true last selected block
   must add **more than h** rooms. Otherwise its removal still leaves
   at least n rooms. For each selected block costing at most h, prove that
   it precedes some other selected block by comparing its lower key with
   the smallest selected upper key. This step matters when costs vary.

These checks establish the shortest prefix reaching n. A failure leaves
the result unresolved. The radial shift uses the enclosure of
`max(min(0, minimum(S)), maximum(E))` on the scores, omitting a term for
an empty group. Choosing a single block at either edge of a provisional
sort would miss uncertainty in the two extrema.

**Finite check.** At the 183 lengths in `2300:97:20000` the symbolic
two-peak target produced legal walks throughout. At 96 bits the opaque
callback selected the same blocks in 93 cases and left the other 90
unresolved. Both calculations used uniform mode. For example, 50,000
rooms worked both ways, while 2,500 and 5,000 required the exact tie
rule. To reproduce the comparison, run

```julia
function check_peaks(n)
    exact = length_plan(n, two_peak; uniform=true)
    @assert length(door_word(first(build(exact)))) == n
    trial = refine(() -> length_plan(n, t -> two_peak(t); mean=1//2, uniform=true);
                   bits=96, maxbits=96)
    isnothing(trial.value) && return false
    @assert exact.tall == trial.value.tall
    true
end
count(check_peaks, 2300:97:20000)
```

## Coordinates and checks

`path` includes both gates and `place` excludes them. Both return `nothing`
for a collision. `build` returns rooms and a Disk in the construction's
stored frame, centered at (−½, 0). Use `door_word(rooms)` to translate a
construction to the entrance convention. Its legal exit is part of the
word. Visits and Julia axis indices start at 1. Counter cells start at 0.
Pass the matching disk to `boundary_profile` and the worst-error routines.

```sh
python3 -m tests.transcripts --check
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/test/words.jl | python3 -m tests.compare_words
```

The first check regenerates the Python reversal and omission histories
in memory. Julia tests read the same [transcripts](../tests/transcripts.json).
The pipeline compares every turn, including the exit, on the five solid
and five Mitchell constructions. Agreement on those inputs is a finite
check. The two implementations can disagree on inputs near a threshold,
as the first experiment demonstrates.
