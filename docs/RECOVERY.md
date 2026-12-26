# One flag per arrival

**Theorem** ([REC-000](FORMALIZATION.md)). For every N ≥ 1 there are 2ᴺ legal walks of 44N + 30 rooms
with identical complete forward disk histories and identical complete
reverse disk histories. One flag per forward arrival recovers all N bits.
In fact the flag records differ **only** at visits

```text
42, 70, 98, …, 42 + 28(N−1).
```

The flag says whether any corner check needed a second attempt. It
survives all four checks of a room. We read it and clear it between rooms.
A flag that stays set for the entire walk gives **zero bits** on this
family. It first fires at visit 6 for every message.

Keep both arithmetic passes and change just the rule for accepting a
bound. [Which certificate did you ask for?](CERTIFICATES.md) shows how
the reader can recover any prescribed subset of the bits this way.

![Two 74-room walks at visit 42. Only the second new room touches the rim.](figures/recovery.svg)

## The experiment

The walker follows the [Doors rules](../README.md). Cantor reports
the exact smallest enclosing disk of the closed unit rooms visited so
far. Neither gate contributes. Compare the results for different walks
at the same visit number, in the same physical frame. Do this separately
from each end. There is no requirement that the two directions agree
with each other.

A verifier checks the new square against the reported disk using the
[original interval calculation](DIAGNOSTICS.md#a-fixed-calculation-on-different-walks).
The reader gets a single bit per arrival. No coordinates, corner labels,
attempt counts or disk reports are needed for decoding. The family,
precision policy and visit numbering are public. Computation is free.

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/doors.jl recover 1011001
```

The command compares a message to its bitwise complement. The
[decoder](../julia/src/Recovery.jl) has access only to the flag vector.

```julia
using Doors
rooms = place(flag_word([1,0,1,1,0,0,1]))
flags = retry_flags(rooms)
decode_flags(flags)             # [1,0,1,1,0,0,1]
findfirst(flags)                # 6
```

## What the arithmetic detects

Apply the verifier when the center is integral and R² = m + ½ for
integer m. Otherwise record zero. At an eligible visit start with
p = max(2, number of binary digits of m) significant bits. Each corner
distance squared D belongs to 2ℤ + ½, since (a+½)² = a(a+1) + ¼ for
integer a. A rim corner of some visited square forces m even. Hence
D ≤ R² is equivalent to D < m+1, with a gap of at least ½.

Convert the corner and center coordinates separately to outward binary
intervals, subtract, square each component and add. Compare with m+1.
If the bounds touch or overlap, rebuild the comparison at 2p bits.
The flag is the OR of the four retry events. Every successful comparison
says `Less`. Failed certification would stop the experiment.

**Rim criterion.** In the original entrance frame, at eligible arrivals
after the first, the flag is set exactly when the new square touches
the rim. This holds for arbitrary walks. Assume sufficient exponent range.

* The origin belongs to the disk, so center coordinates have magnitude
  at most R and corner coordinates at most 2R. At 2p bits the coordinates
  and differences are exact, since 4R < 4·2^(p/2) ≤ 2^(2p). The squares
  and their sum lie on a quarter grid below 2^p, also exact at 2p.
* After the first arrival m ≥ 2. At p bits the spacing at m is one
  and m+1 is representable. The first upper bound for a rim corner
  must reach at least m+1. At the first arrival m = 0 and the calculation
  is exact immediately.
* For an interior corner D ≤ m−3/2. At p ≥ 4 all input coordinates
  are exact by 4R < 4·2^(p/2) ≤ 2^p. For m = 2, 4, 6 the center
  coordinates have magnitude at most 1, 1, 2 respectively. Interior
  component magnitudes are at most ½, 1½, 1½, so these corner coordinates
  and differences fit too. Each square has fractional part ¼ and rounds
  up by at most ¾. The sum of the upper bounds is at most m, so even
  rounded upwards it remains below m+1.

Consequently a disk revision at an eligible visit always sets the flag.
A changing disk must touch the new square. The useful case is an
**unchanged** disk with an optional new contact. Starting at p+2 bits
would resolve every check on the first try by the same grid argument.
The communication depends on the verifier's arithmetic.

## Building the walk

For the proof only, shift every x coordinate one unit right. The
entrance is (1,−1) and the first room is (1,0). For each bit b, indexed
by j = 0,…,N−1, put h = 14+8j and a = 2−2b. The following 14 rooms
start at visit 30+28j. Read across each line.

```text
(h,6)    (h,5)    (h−1,5)  (h−1,4)  (h−2,4)  (h−2,3)  (h−3,3)
(h−3,2)  (h−2,2)  (h−2,1)  (h−1,1)  (h−1,a)  (h,a)    (h,1)
```

The two variable rooms are numbers 12 and 13 in this list. Between
successive lists visit the following pairs, in increasing column order.

| Column | Heights in visit order |
|---|---|
| h+1 through h+6 | For column h+i visit i, i+1 |
| h+7 | 7, 6 |

The first 29 rooms are (1,0), (0,0), (0,1), (1,1), then
(i−1,i), (i,i) for i = 2,…,5. Starting at (5,5) take the four steps
north, east, south, east three times. From (11,5) visit (11,6),
(12,6), (12,7), (13,7), (13,6).

After the last list put X = h+2. Visit (X−1,1), (X−1,0), (X,0),
(X,−1). Travel west in rows −1 and −2. For each odd x from X−1
down to 3 visit (x,−1), (x,−2), (x−1,−2), (x−1,−1), dropping
the last (2,−1). Exit from (2,−2) to (2,−3).

The steps alternate axes, including at the joins. The last three
columns approaching each list use heights 5–7 at h−3 and h−2, and
6–7 at h−1. The list stays below those occupied heights there. Its
next bridge uses fresh columns. The return uses fresh rows after its
two new columns and stops short of the entrance. Both gates are free.
Counting gives 29 + 14N + 14(N−1) + (16N+15) = 44N+30 rooms.

## Why both disk histories agree

It suffices to flip one bit, keeping all others fixed.

**Forward, while the bit is being written.** On reaching (h,6),
the opposite outer corners of (0,0) and (h,6) force the disk

```text
center (h/2, 3)        R² = ((h+1)² + 49)/4.
```

It contains columns 0 through h at heights 0 through 6. Earlier
height-7 rooms are interior by at least one column, saving at least
h units of squared horizontal distance. They need only 8 extra units
vertically. This disk therefore stays fixed through (h,1). The first
variable room lies a column inside. The second touches the rim exactly
when a = 0. The rim criterion gives flag b at visit 42+28j.

**A bound for later reports.** Suppose a disk contains two squares
at the same height y and horizontal separation W. At a column z units
from the left, 0 ≤ z ≤ W, it has at least z(W−z) spare units of squared
distance for a square at height y. Indeed, interpolate the squared
distances of corresponding corners. The squared distance of their
interpolant is smaller by exactly z(W−z). Moving the square to height
a costs at most

```text
(|a−v|+½)² − (|y−v|+½)²
```

for the farthest corner, where v is the disk center height. A minimum
disk has v between the smallest and largest room heights, since moving
an outside center toward that interval reduces all farthest distances.

**Forward, after the join.** The next room is (h+1,1). From here on,
take the minimum disk of the common rooms alone. It contains (0,1)
and (h+1,1). At h−1 and h the respective savings are 2(h−1) and h.
Both are at least 14.
For −2 ≤ v ≤ 7 the cost of moving to either 0 or 2 is at most 14.
Both versions of the variable rooms fit. Adding them cannot change
the disk. This argument does not require successive disks to be nested.

**Reverse.** Before either variable room, the return has already
supplied (3,−1) and (X,−1). Now W = X−3 ≥ 13. Every variable column
lies at least two columns inside, saving at least 2(W−2) ≥ 22. Moving
from −1 to 0 or 2 costs at most 18 over the same range of v. Both
versions fit the common disk at every remaining reverse prefix.

This proves equality at every visit, including both joins. All common
arrivals have identical inputs to the verifier. Of the two differing
arrivals, only the second can set the flag. Thus the displayed samples
recover the whole message. For uniform messages the two disk histories
give zero bits, and the forward flags give N. Keeping a single never-cleared
flag can in general distinguish at most n+1 first-event times, including
no event, on an n-room walk.

## Rate and checks

The lower bound holds at every sufficiently large length. For N ≥ 2
one can pad the return by 0 to 43 rooms. Start with the former exit
and zigzag east on rows −3 and −4, using the next step as the exit.
Now v ≥ −4. The forward cost remains at most 14. The reverse cost is
at most 30 and W ≥ 21, giving at least 38 spare units. Thus at length
n ≥ 118 one can recover at least floor((n−30)/44) bits. The Julia
encoder and decoder use the unpadded length. One bit per room trivially
bounds recovery above by n. **The growth is linear. The best rate is open.**

The [Julia tests](../julia/test/recovery.jl) compare every disk in
both directions for all 30 messages of lengths 1–4, check the complete
flag vectors and exercise the longest padding. The [Python check](../tests/test_recovery.py)
reads both words and flag records from the figure, recomputes the exact
disks and predicts the flags by the rim criterion. Regenerate the drawing
with `julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/recovery.jl`.
