# Doors

[**Unrolled**](https://protonk.github.io/doors/) · A full-screen walk you can play by touch.
[Offline copy](docs/index.html)

**How much of a computation can disappear from a correct answer?**

[Read the paper](https://protonk.github.io/doors/paper/) ·
[PDF](https://protonk.github.io/doors/paper/doors.pdf) ·
[Lean statements](https://protonk.github.io/doors/paper/proofs.html)

A Doors walk starts at (0, 0), facing north from (0, −1). Each L or R
turns you 90° and moves you one square. The last move takes you outside.
Every square in **entrance → rooms → exit** must be distinct. That’s why
`LLL` fails on the last turn. It returns to the entrance.

After each arrival, Cantor reports the smallest disk enclosing all the
rooms so far. We can encode any message of a given length without
changing Cantor’s reports, even when he follows the walk in reverse.
One extra bit per arrival reveals the message. It records whether a
corner check needed a second try.
[Construction and proof](docs/RECOVERY.md) ·
[Three certificates](docs/CERTIFICATES.md) ·
[Lean proofs and claim lookup](docs/FORMALIZATION.md)

## Explore

- [Three breaths, one echo](https://protonk.github.io/doors/figures/breath.html)
  lets you hear what disappears when the gaps close.
- [The Doors Dozen](https://protonk.github.io/doors/figures/dozen.html)
  follows twelve walks from both ends.
- [The Persistence of Memory](https://protonk.github.io/doors/figures/memory.html)
  lets you choose when to clear that bit.
- [The Arithmetic Microscope](https://protonk.github.io/doors/figures/microscope.html)
  lets you change the precision used to build a walk.

[How the instruments work](docs/INSTRUMENTS.md) ·
[Experiment guide](docs/EXPERIMENTS.md) ·
[Julia setup and Python checks](docs/JULIA.md)
