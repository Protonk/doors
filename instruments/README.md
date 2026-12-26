# Play Doors

| Instrument | Try it |
|---|---|
| [Unrolled](https://protonk.github.io/doors/) | Draw on the gold curve. Catch a slice of the disk and watch its gaps close. |
| [Three breaths, one echo](https://protonk.github.io/doors/figures/breath.html) | Choose a direction and listen to the slice before and after the gaps close. |
| [The Doors Dozen](https://protonk.github.io/doors/figures/dozen.html) | Follow twelve walks from opposite ends. Watch when each moving circle settles. |
| [The Persistence of Memory](https://protonk.github.io/doors/figures/memory.html) | Drag the comb to change when a flag clears. See which messages remain possible. |
| [The Arithmetic Microscope](https://protonk.github.io/doors/figures/microscope.html) | Hold the target still and vary the precision. Look for rooms that appear and disappear. |

For offline use, open [Unrolled](../docs/index.html) or the corresponding
HTML file in [figures](../docs/figures/) from a checkout.

## Reproduce

The [Julia builders](../julia/lab/) combine the templates and scripts here
with precomputed data. Run from the repository root after [setting up Julia](../docs/JULIA.md#start-here).
Omit `--check` to regenerate a page.

```sh
julia +1.13.5 --project=julia --startup-file=no --threads=1 julia/lab/build.jl unrolled --check
node instruments/tests/instruments.js
```

The same builder accepts `memory`, `microscope` and `breath`.
See the [instrument notes](../docs/INSTRUMENTS.md#reproduce),
[sound checks](../docs/BREATH.md) and [Dozen generator](../docs/REVERSAL.md#the-doors-dozen)
for the remaining commands.
