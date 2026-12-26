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
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/doors.jl threshold
```

The first installation downloads packages. The manifest records the
dependency versions. Use a single thread because changing the working
precision of BigFloat affects other computations in the same process.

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
from doors_core.weave import weave
for i in (-1, 0, 1):
    g = Fraction(52, 11833) + Fraction(i, 2**80)
    print(len(weave(7, lambda x: float(g))[0]))
PY
```

## Other entry points

Replace `threshold` in the command above with any of these arguments.

| Arguments | Result |
|---|---|
| `walk LLRLLRLLRLR` | Registered histories, gap areas and four fits |
| `cantor 1011001` | A word, two sequences of heights and the decoded bits |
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
refine(() -> plan(7; n=3000); bits=16, maxbits=128).attempts
```

The last example retries the entire plan. At 16 bits some margins overlap.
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
- For the Mitchell function, `plan` proposes a stable permutation by lower
  endpoints, then verifies every adjacent comparison before using the
  ranking. Exact ties keep slab and local column order. Its audit counts
  the block comparisons in the selected layout. A required comparison
  that cannot be decided throws `Indeterminate` for `refine` to retry.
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
