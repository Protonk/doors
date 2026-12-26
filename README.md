# Doors

[**Unrolled**](https://protonk.github.io/doors/) · A full-screen walk you can play by touch.

**How much of a computation can disappear from a correct answer?**

[Read the paper](https://protonk.github.io/doors/paper/) ·
[Explore the instruments](instruments/README.md) ·
[Inspect the proofs](https://protonk.github.io/doors/paper/proofs.html)

A Doors walk starts at (0, 0), facing north from (0, −1). Each L or R
turns you 90° and moves you one square. The last move takes you outside.
Every square in **entrance → rooms → exit** must be distinct. That’s why
`LLL` fails on the last turn. It returns to the entrance.

After each arrival, Cantor reports the smallest disk covering the rooms
visited so far. We can encode any message of a given length without
changing Cantor’s reports, even when he follows the walk in reverse.
One bit per arrival reveals the message. It records whether a corner
check needed a second try.

The paper asks two questions. Which walk produced a truthful record?
Can a reader tell whether a submitted answer is correct?

## Repository

- [Research notes](docs/README.md) · [Paper source](paper/) · [PDF](https://protonk.github.io/doors/paper/doors.pdf)
- [Julia experiments](julia/) · [Python reference](python/) · [Shared checks](tests/)
- [Lean proofs](lean/) · [Claim lookup](docs/FORMALIZATION.md#follow-a-claim) · [Verification tools](tools/)
