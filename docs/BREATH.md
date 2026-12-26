# Three breaths, one echo

[Listen](https://protonk.github.io/doors/figures/breath.html) ·
[Play just the recording](https://protonk.github.io/doors/figures/three-breaths.wav) ·
[Return to Unrolled](https://protonk.github.io/doors/)

Play all three pairs. The first breath stops for almost half its sweep,
then comes back for a last puff. Listen for that puff in the echo.

Touch the strip to hear any of 2,048 directions. Lift to play. In this
view each ribbon has the same width at both ends. Its sideways movement
is the time lost to earlier gaps. The arrow keys move one slice, or
sixteen with Shift. Enter plays the pair. Escape stops it. Try
[slice 28 at half speed](https://protonk.github.io/doors/figures/breath.html#slice=28&slow=1).
The address remembers the selected slice and speed. Playback always
requires a gesture.

## What agrees

Freeze the [opening of Unrolled](INSTRUMENTS.md#unrolled) at time zero.
Its 4,248 rooms fill a subset of a disk of squared radius 11833/4.
Sweep from center to rim in 780 ms. The clock is linear in **squared
radius**. In one direction the distance along that clock spent in rooms
is precisely the thickness drawn in turquoise, scaled by 780 ms.

For the listening piece, take the midpoint of angular column
`(j + 1/2) / 2048` turns and sample squared relative radius at
`(k + 1/2) / 37440`, starting both indices at zero. The strip is cut
212 columns before zero and its colors help locate directions. Its shape
and audio use the same runs of occupied ticks.

| Slice | Longest internal gap, ticks | Occupied ticks | Continuous thickness × 37,440, approximately |
|---:|---:|---:|---:|
| 28 | 17,957 | 19,034 | 19,033.998 |
| 1209 | 1,220 | 19,034 | 19,033.076 |
| 1525 | 886 | 19,034 | 19,032.416 |

Equality here belongs to the sampled clock. The continuous values in
the last column come from the browser's numerical ray traversal. Rounding
a continuous total once can give a different answer from counting
midpoints in each occupied interval.

[Julia](../julia/lab/breath.jl) rebuilds the opening wave from rational
coefficients, bounds the trigonometric evaluations, rounds its knots
to units of 1/256 and makes the block decisions with integer products.
For a vertical wall at distance `d` along x the clock crossing is
`37440 d² / (R² cos² θ)`. Use sine for horizontal walls. In this frame
x walls are integral and y walls have half-integral coordinates.
The nearest integer to a crossing gives the number of preceding
midpoints. A bound touching a half-integer forces a retry from the
inputs. Failure to separate the bounds stops the build. Two crossings
in the same clock cell have no sample between them. The export stores
half-open runs of occupied indices.

## What plays

The [renderer](../instruments/breath-sound.js) makes a deterministic
stream of filtered noise. The air advances one sample per occupied
tick and waits during gaps. The echo takes the same sequence in one
continuous run. A 2 ms fade at each end of each run softens clicks.
The shortest runs may be effectively silent. Splicing the already
faded audio would retain extra fades, so the echo is rendered from the
source. Equal occupied counts give identical Float32 echo buffers at
the same speed, even when the original patterns of silence differ.

Half speed doubles the ticks in each interval with the same 48 kHz
source rate. It keeps the character of the air and the original
sampling decisions. The printed counts refer to the original clock.
A gesture starts a single buffer with 100 ms of lead-in. From the last
occupied tick allow 850 ms to the echo and 1,150 ms from echo to next
breath. At half speed these pauses are 1,500 and 1,800 ms. A device
may resample the stream or add output latency.

## Blind comparison

[Try a comparison](https://protonk.github.io/doors/figures/breath.html#blind=1).
The page draws a fresh slice uniformly from the other 2,045 on each
trial, or from the three selected examples if requested. A separate
coin flip places the echo in A or B. Replays and speed changes retain
the trial. Changing the sampling pool or comparison rule starts a new
one. The URL opens the mode without revealing an answer.

Both replies have the same buffer length. For the alternative, fit
the span from the first through the last occupied tick into the echo
duration. Including the silence beyond the final room would have let
a listener identify some replies just by how early they fell quiet.
**Keep timbre** rescales the interval boundaries and plays the same
noise source through them. Turn it off for a windowed-sinc speedup of
the actual breath, which can give away the answer by changing the pitch.

This is an informal listening comparison. Total energy and perceived
duration can still differ. Across 2,048 slices at each speed, both
alternatives differed from their corresponding echo in Float32 samples.
That leaves open which differences a listener can hear. For example,
in 17 normal-speed and 8 half-speed timbre-preserving alternatives,
the sum of squared amplitudes in the final 20 ms was below 0.01.
That cutoff describes a signal, without assigning a threshold to a listener.

## Reproduce

From the repository root with the [Julia environment](JULIA.md) ready,
omit `--check` on the first two commands to regenerate the HTML and the
16-bit mono recording. The standalone HTML synthesizes the audio locally.
The WAV is a fallback and can also be heard on its own.

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/lab/build.jl breath --check
node instruments/breath-preview.mjs --check
python3 -m unittest tests.test_breath
node instruments/tests/breath-sound.js
node instruments/tests/breath-columns.js --full
```

The Python check reconstructs rooms independently from the exported
knots and tests eight columns. The JavaScript check evaluates the
published opening directly at all 76,677,120 midpoints and compares
the three echoes bit for bit. The optional `--full` pass renders all
four signals at both speeds on every slice and checks clipping,
distinctness and lengths. The runtime needs no server or packages.
