# I Forgot to Remember to Forget

> *I Forgot to Remember to Forget*
>
> — Elvis Presley, 1955

Open [The Persistence of Memory](figures/memory.html) or
[The Arithmetic Microscope](figures/microscope.html) in a browser.
Download the HTML if the repository viewer shows source. Each is a
complete offline page. The drawings are for the visitor. The mathematical
reader receives only the specified reports.

## Unrolled

[Play the installation](https://protonk.github.io/doors/) or open
[index.html](index.html) offline. Tap to shape the walk and send a pair
of lights through it. Drag along the strip to spin it. Tap the moving
strip to catch a toss. Drag across the strip or draw directly on the
curves to reshape the walk. You can continue the stroke between views.

After four seconds of rest, the drawing gradually rejoins the wave.
Arrow keys turn or shape it. Space holds or resumes the idle animation
when the canvas has focus. With reduced motion the field stays put
between gestures and the lights respond to touch. The two corner buttons
restore the opening state and show a short introduction with a link to
the repository. The [gesture checks](../instruments/tests/gestures.js) exercise both
screen orientations through the JavaScript tests below.

This is the microscope's height-7 construction with a moving target.
The brush updates a periodic profile on 128 diamond knots, each rounded
to units of 1/256 before the exact block comparison. Each pixel samples
one room or gap at a turn and a squared relative radius. Color follows
the physical slab. When a change earlier in the walk renumbers a light's
room, the light keeps its physical location. If that room disappears,
the light moves to a nearby surviving room in strip coordinates.
The layout turns through 90 degrees on a portrait screen.

The **gold** curve follows the same quantized target used to choose
the blocks. **Turquoise** gives the occupied thickness of the resulting
walk. Both share the strip's angular cut. Small movements of gold can
leave turquoise still until a block changes. At each displayed column
the microscope's ray traversal sums occupied intervals in squared
relative radius. Closing the gaps preserves their order and slab colors.
Lift a finger after drawing to see one slice settle into that stack.
With reduced motion the slice appears in place and fades.

Gold can ask for a thickness the walk cannot produce. A short block's
rooms are a subset of its tall version's rooms, including the two rooms
that used to form its cap. The passages between blocks stay fixed. Hence
at every angle the all-short and all-tall walks bound turquoise from below
and above. These bounds do not imply that every intermediate value is
attainable.

The angular means at the two extremes are the occupied areas divided by
the disk area, or 1,992 and 5,672 divided by `π × 11833/4`. That gives
about 0.214 and 0.610. The [opening check](../instruments/tests/instruments.js)
also compares each target to its own local limits. Of 2,048 angular
midpoints, gold is below the floor at 294 and above the ceiling at 630.
At column 558 the opening target is about 0.976 and the walk already
reaches its local ceiling of 0.513. These are numerical observations
for this opening.

The silent installation links to [Three breaths, one echo](https://protonk.github.io/doors/figures/breath.html)
under **?**. Its [listening notes](BREATH.md) describe how to hear
the same slice before and after closing the gaps.

Regenerate the standalone page with
`julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/lab/build.jl unrolled`.
GitHub Pages serves the static `docs` directory on `main`.

## The Persistence of Memory

Try the [six-bit word at the last room](figures/memory.html#word=101101&t=294&mode=periodic&k=14&phase=2).
Tap the minus beside Phase. **One possibility becomes 64.** Tap plus to
get the message back. Both walks, every disk and every arithmetic
operation stayed put.

Drag the drawings to scrub or use the transport. Overlay registers the
two walks, close-up follows the arrival. Black diamonds force the common
disk. Gold rings mark corners requiring a second attempt. The tape shows
corner events, their OR within the room, and the state of the lamp. Pale
color carries an earlier event. At a spaced reading the small open or
filled circle gives the delivered bit. The dimmed future supplies no evidence.
Arrow keys step, Shift with arrows changes phase, R reverses playback.
Reversing playback rewinds the same forward history.

### What gets delivered

Use the unpadded [recovery construction](RECOVERY.md). At a visit, the
verifier has four time slots, SW, NW, SE, NE. A skipped check contributes
zero. The flag starts at zero and ORs in the retries. The only operation
available to the reader during the walk is **read, then clear**. We charge
one reset for that operation. The end has one free reading that leaves
the lamp alone unless a tooth also clears it there. There is no implicit reading at a
paused playhead and no continuous inspection. The displayed running lamp
belongs to the visitor.

Corner mode reads each slot. Room mode reads the last slot of each room.
Periodic mode reads after visits congruent to φ modulo k. Drag the rail to
translate the comb and the gold handle to change k. Manual mode permits
arbitrary room boundaries. Never gives just the final reading. The visitor
can replay counterfactual schedules, each time starting the reader afresh.
An adaptive reader would have only earlier delivered values to guide it.

### The exact count and the price of identification

**Theorem.** Write sⱼ = 42 + 28j for 0 ≤ j < N. Cut the tape at the
delivered readings through t. In the completed segments, let r count the
sⱼ southeast slots that share their segment with no fixed retry. Then

```text
Mₜ = 2^(N − r)                 Iₜ = r bits.
```

For N ≥ 2, exactly **2N paid resets** suffice and are necessary to identify
any one message uniquely, even adaptively. For N = 1 the cost is one.

Here is the geometric reason. The [rim criterion](RECOVERY.md#what-the-arithmetic-detects)
makes the only variable retry the southeast corner at sⱼ. There are fixed
retries on both sides of each such slot, with one exception at the very end
for N = 1. We give the details since the fixed ones do all the masking.

Use the shifted coordinates of the construction, h = 14 + 8j. The room
(h,6) at sⱼ − 12 makes the established diameter with (0,0).

* For a nonfinal bit, (h+2,2) arrives at sⱼ + 4. Together with (0,0)
  it forces center ((h+2)/2,1) and R² = ((h+3)²+9)/4.
* For the final bit, (h+2,−1) arrives at sⱼ + 5. Together with (0,1)
  it forces center ((h+2)/2,0) and the same squared radius when h ≥ 22.

For coverage put z = min(x,h+2−x). The farthest vertical edge in
column x lies (h+3)/2 − z from the disk axis. The saving in squared
horizontal distance is therefore z(h+3−z). The allowed squared vertical
distance starts at 9/4. In columns 1 and 2 the heights reach at most
2 and 3, costing at most 4 and 10 extra. Between 3 and h−1 the saving
is at least 3h. Height 7 costs at most 40 in the first disk, 54 in the
second, covered since respectively h ≥ 14 and h ≥ 22.
Column h has height at most 6, costing at most 28 or 40 against savings
2(h+1). Column h+1 reaches 2 or 1 respectively. The extreme squares fit
directly. Both disks are eligible and the arriving room touches the rim.
For the exceptional one-bit walk the finite record has fixed retries
only at 6,10,14,18,22,26,30.

A segment with a fixed retry always delivers one. A segment without one
can contain at most one variable slot, because there is a fixed retry
between consecutive variables. Thus each reading is constant or gives one
particular bit. The remaining bits are independently free, proving the
count. For any deterministic adaptive policy, all messages consistent
with the readings also induce the same choices of reading times.
Randomization with a fixed seed has the same property.

Each variable needs a cut discarding the preceding fixed retry and a
reading before the following fixed retry. The separating retry prevents
sharing these two cuts between consecutive bits. Leaving any bit
unread leaves its flip possible, even for a particular message. Reading
after sⱼ − 1 and sⱼ achieves the bound. For one bit the terminal reading
serves as the second cut. These arguments also allow cuts between
corners. In a different model with free nonclearing inspections, N blind
resets just before the variables and N inspections just after suffice.
At least one reset after each preceding fixed retry remains necessary.
If the reader cannot inspect between resets, the 2N result applies.

The [single-tooth experiment](figures/memory.html#word=101101&t=98&mode=manual&read=97&overlay=1)
has discarded the preceding fixed light. Tap **Toggle here**. One
additional reading identifies bit three. Reading again in a segment of
known zeros would add nothing.

### Counting a comb

For each bit let L and U be the preceding and following fixed retry
visits, using n+1 when no following retry exists. Set
d = (φ − sⱼ) mod k in 0,…,k−1 and e = min(n,sⱼ+d). The bit is known at t
exactly when

```text
sⱼ + d − k ≥ L,     e < U,     e ≤ t.
```

The left boundary discards L, the right boundary reads before U. Summing
these indicators computes the whole period–phase landscape in O(N)
given the fixed retries. No enumeration of messages is needed. For the
six-bit example the number of learned bits at the terminal reading is

| k | phases starting at zero | learned bits |
|---|---|---|
| 14 | 0, 1 | 0 |
| 14 | 2, 3 | 6 |
| 14 | 4 | 1 |
| 14 | 5 through 13 | 0 |
| 28 | every phase | 0 |

The message cadence and the useful comb spacing differ. These rows are
finite checks. The browser uses the segment rule for any schedule. It
draws up to 1,024 marks by alternating horizontal and vertical binary
subdivision. After ten bits each mark groups compatible suffixes.
The editable range is 1–16 bits. Julia supplies both extreme words,
all exact prefix disks and common support sets. The proof permits
independent substitution of the two rooms and one retry for each bit.

## The Arithmetic Microscope

Start at [Mitchell, height 9, 11 bits](figures/microscope.html#target=mitchell&b=9&p=11).
Tap **+** beside the room count. A blue block disappears from the trial.
Pin either walk, move the selection, and tap the disk to enlarge any
region. Hold height or hold bits to constrain a drag. Arrow keys move
one sampled cell. **Trace path** records the cells crossed by a drag, or
offers four paths to retrace. Its bars encode log₂(1 + rooms changed)
against the local reference. Gold denotes an unanswered comparison.

### Numerical contract

* The geometric input is the odd height b = 7,9,…,23 in the
  [ordinary slab construction](LIMIT.md). At each block ray (u,v),
  depth is (u²+v²)/R². The free rule chooses tall exactly when
  g − depth ≥ 0. Prescribed count chooses the largest floor(B/2)
  scores among B blocks with stable slab-order ties. Its n is the
  all-short length plus 4(b−3) floor(B/2). This samples a sequence of
  counts with the height specified and no partial final block. It does
  not search over heights for each n.
* Each short block's six rooms are contained in the tall block. The
  bottom connections do not change. Disjoint blocks therefore account
  for exactly 4(b−3) rooms per flip. Fixed-count differences exchange
  equal numbers. The browser also compares physical sets directly when
  pinned, with one unit scale and both disk centers at the origin. It
  reconstructs the passage order from the exported integer slab bounds.
* Samples are 6–24, 28, 32, 40, 53, 64, 69–77, 80 and 96 significant
  bits. **All bits** shows this entire list. Rows are categorical. No
  interpolation fills the unsampled precisions. The height and precision
  labels always refer to the live walk. A reference row repeats the
  independent reference, ignoring p.
* The three targets are the normalized Mitchell residual of the
  [fit experiments](JULIA.md), the constant 52/11833 − 2⁻⁸⁰ and
  cos²(2πx). Julia's `plan` uses exact rationals for the last two,
  including u²/(u²+v²) for the peaks. Mitchell uses outward intervals
  from 192 bits with a 768-bit ceiling. All 54 references succeeded.
  An absent reference would appear crossed on gold.
* In **Rounded**, Julia starts from integer rays and exact target inputs
  every time. Depth and the constant are each rounded once by dividing
  exact operands. Two peaks rounds u² and u²+v² before division.
  Mitchell uses `Doors.turn` and `mitchell` in BigFloat, rebuilding the
  angle, logarithms and peak. Analytic values are clamped to [0,1].
  Arithmetic including margin subtraction runs at p with nearest-even,
  downward or upward rounding. Directed evaluation of a composite score
  alone supplies no certificate. The exponent range is MPFR's. At 53
  bits the rational threshold reproduces the original binary64 result.
* **Interval budget** rebuilds outward enclosures and asks
  `Doors.decide` for a separated sign or exact point equality. The two
  rational targets enclose their mathematical values directly. Fixed
  count uses `verify_prefix` across the cutoff. **Adaptive** doubles
  the initial p up to 96, sharing only identical fresh evaluations between
  runs. Successful decisions are checked against the independent plan.
  A failed budget appears gold and supplies no trial walk. A tie between
  equal non-point enclosures can remain unresolved at every budget,
  e.g. the height-7 fixed-count constant has an exact symmetric cutoff.
* The first disagreement is the first changed key in construction order.
  For a quota the inspector pairs it with the first exchanged key on the
  opposite side. These are selection witnesses, independent of the sort
  implementation. Field intensity grows logarithmically with changed
  rooms, with a visible floor. **Pin walk** changes the comparison in the
  drawing only. The field, audit and path keep their original reference.
* The upper [strip](STRIP.md) samples 512 midpoint directions. A grid
  traversal intersects each ray with unit cells from center to rim.
  The vertical measure is squared radius divided by R². The lower
  profile sums occupied intervals per ray. Its displayed RMS uses these
  same directions and rounds to four decimals. This is a browser
  diagnostic, separate from the certified block decisions. Each pinned
  profile uses its own disk radius and both errors use the live target.

### A small theorem about more precision

[Hold b = 7 at the threshold](figures/microscope.html#target=threshold&b=7&p=71&zoom=1&lock=height).
Write t = 52/11833. There are two nearest blocks of depth t. All others
are farther. The exact target is t − 2⁻⁸⁰. Rounding both operands in
the same direction preserves weak order. Thus the free construction
agrees exactly when the rounded target is strictly below rounded t.

Both numbers are in [2⁻⁸,2⁻⁷), so one unit at p bits is 2^(−p−7).
In these units the gap is 2^(p−73). Neither number is a dyadic rational.
At p ≥ 73 their rounded representations are necessarily distinct.
For p = 2,…,72 a finite integer calculation suffices. Round
52·2^(p+7)/11833 and that fraction minus 2^(p−73). The
[Python witness](../tests/test_instruments.py) checks every such p.

| Rounding | First agreement | Agreement at every later precision starting at |
|---|---:|---:|
| Nearest even | 71 | 73 |
| Down or up | 72 | 72 |

At 71 the fractional part of scaled t is 6438/11833. Subtracting ¼
crosses the midpoint. At 72 it is 1043/11833. Subtracting ½ stays
within the same rounding cell. Both blocks return, for 32 extra rooms.
At 73 the gap is a whole unit. The 71-bit agreement is an isolated
success. An outward certificate for this comparison first succeeds
at **74** in the field. Being right and certifying it occur at different
precisions.

### Finite observations

For free Mitchell with nearest rounding, the first success and the first
success followed only by successes **in the sampled suffix** are

| Height | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| First | 10 | 11 | 13 | 12 | 14 | 16 | 16 | 16 | 15 |
| Through sample | 10 | 15 | 13 | 12 | 14 | 18 | 18 | 16 | 18 |

At b = 9, block 141 on ray (38,−23) drops out at 12, 13 and 14
bits. Its 12-bit margin is −29/8192. At 16, 17, 18 bits respectively
eight, six and nine heights agree. Taller slabs sometimes need fewer
bits. Changing rounding matters too. At b = 9 the sampled suffix starts
at 17 rounding down and 11 rounding up. The constant free target is
insensitive at every sampled precision for b = 9 through 21 under
nearest rounding.

[Two walks reporting 0.3294](figures/microscope.html#target=mitchell&b=7&p=7&quota=fixed&dir=up&pin=%7B%22b%22%3A7%2C%22p%22%3A7%2C%22quota%22%3A%22fixed%22%2C%22dir%22%3A%22down%22%7D)
both contain 3,832 rooms. At seven bits the upward and downward runs
exchange 128 rooms each way. The sampled RMS readouts agree to four
places. This says nothing about equality of the underlying integrals.

The path instrument samples a finite grid. Neither iterated limit, an
asymptotic cost of refinement, nor a periodic law follows from these
rows. An interesting next problem is to bound the smallest nonzero
decision margin as a function of slab height, separately from the
arithmetic error in evaluating it.

### Drawing a fixed target

For a ray (u,v) put D = |u| + |v|. The turn around the unit diamond is
q = (1 − u/D)/4 above the horizontal axis and (3 + u/D)/4 below.
Draw 32 periodic heights in units of 1/256, interpolated linearly
in q. The display maps back to ordinary angle. Each block samples a
rational with denominator 256D. The browser compares integer cross
products exactly, or directly rounds the two positive operands to
6–24 significant bits by integer quotient and remainder. Zero is exact.
On this layout D < 1,100, 4R² < 1,200,000 and normalized scaled
dividends stay below 2⁴⁵. No integer exceeds binary64's exact range.
Since both operands are rounded monotonically, the free drawn target
can gain rooms but cannot lose any. This mode uses the free rule only,
with exact reference and three rounding directions.

## Reproduce

Use Julia 1.13.5 with the project instantiated as in the [Julia guide](JULIA.md).
All computations run locally. Omit `--check` to rewrite the two pages.

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/lab/build.jl memory --check
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/lab/build.jl microscope --check
python3 -m unittest tests.test_instruments
node instruments/tests/instruments.js
```

The last command can instead use JavaScriptCore's `jsc`. Neither page
requires Node, a server, packages in the browser or an internet connection.
[Julia](../julia/lab/) injects its records and the [HTML, CSS and JavaScript](../instruments/)
into the standalone pages. Python recomputes selected prefix histories,
the threshold arithmetic and the exact two-peak choices. The
[JavaScript checks](../instruments/tests/instruments.js) exercise the embedded models,
enumerate the reader's equivalence classes through five bits for a set
of schedules and prefixes, check the Julia ordered route checksums,
compare physical differences and test strip area and the RMS collision.

**Copy link** writes a reproducible fragment. A local file URL needs the
same file path on the recipient's machine. To share across machines,
send the HTML and fragment together or host the HTML unchanged and use
the hosted URL. Examples of fragments follow.

```text
memory.html#word=101101&t=294&mode=periodic&k=14&phase=1
memory.html#word=101101&t=98&mode=manual&read=97,98&overlay=1
microscope.html#target=threshold&b=7&p=72&zoom=1
microscope.html#target=mitchell&b=9&p=12&method=interval
microscope.html#target=peaks&b=11&p=8&dir=down&quota=fixed
```
