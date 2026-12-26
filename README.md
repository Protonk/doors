# Doors

[**Unrolled**](https://protonk.github.io/doors/) · A full-screen walk you can play by touch.
[Offline copy](docs/index.html)

**How much of a computation can disappear from a correct answer?**

Enter the unit square at (0, 0) facing north from (0, −1). Each L or R
turns you 90° and moves you one square. The last move takes you outside.
Every square in **entrance → n rooms → exit** must be distinct. For
example, `LLL` fails because the last turn returns to the entrance.

After every arrival, Cantor reports the exact smallest disk enclosing
all rooms visited so far. A verifier checks that the new room fits.
The reader gets one extra bit per room. Did any corner check need
more precision?

![Two walks at visit 42 have the same enclosing disk. Only the room on the right sets the retry flag.](docs/figures/recovery.svg)

For any N-bit message we can build a walk of **44N + 30 rooms**.
Every message of that length produces the same complete disk reports
from both ends. The reader can recover the message from the forward
flags alone, at visits 42, 70, 98 and every 28 rooms thereafter until
all N bits are read. Leave the flag set across rooms and every message
looks alike again. [Construction and proof](docs/RECOVERY.md)

## Two instruments

Open either HTML file locally. Each contains its own data and works offline.

- [The Persistence of Memory](docs/figures/memory.html) lets you slide the
  read-and-clear schedule over two complementary walks. Move the phase
  from 2 to 1 to see which messages return.
- [The Arithmetic Microscope](docs/figures/microscope.html) holds a target
  fixed while you vary precision and slab height. Try **+32 rooms**, then
  compare 71, 72 and 73 bits.

[Experiments, proofs and reproduction](docs/INSTRUMENTS.md)

## Try it

From the repository root, with [Julia 1.13.5](docs/JULIA.md) installed,
run the first command once and give the second any nonempty binary string.

```sh
julia +1.13.5 --project=julia -e 'import Pkg; Pkg.instantiate()'
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/doors.jl recover 1011001
```

```text
338 rooms    all disk reports match in both directions
different flags    42, 70, 98, 126, 154, 182, 210
read and clear     1011001    complement 0100110
never clear        first retry at visit 6 on both walks
```

The command checks every report against the complementary walk.
[Recovery.jl](julia/src/Recovery.jl) contains the encoder, verifier loop
and decoder. [Diagnostics.jl](julia/src/Diagnostics.jl) evaluates the
four corners. [Arithmetic.jl](julia/src/Arithmetic.jl) retries uncertain
comparisons from exact inputs.

## Related experiments

- [Cantor](docs/CANTOR.md) can recover a message by forgetting his first
  room. [Toggle the omission](docs/figures/cantor.html) in a local browser.
- [Diagnostics](docs/DIAGNOSTICS.md) studies which additions were inexact
  and [which corner tried twice](docs/figures/diagnostics.html).
- The [experiment guide](docs/EXPERIMENTS.md) collects the [Doors Dozen](docs/figures/dozen.html),
  reversal, unrolled strips, approximation and disk filling. Python's
  standard-library examples now run as modules, such as
  `python3 -m examples.walk 32 --seed 42`.

## Run the checks

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 -e 'import Pkg; Pkg.test()'
python3 -m unittest
python3 -m doctest README.md docs/*.md
python3 -m tests.transcripts --check
```

The [Python geometry](doors_core/) independently checks the two walks
and all 148 flags in the figure. The [porting notes](docs/PORTING.md)
describe the shared fixtures and numerical comparisons.
