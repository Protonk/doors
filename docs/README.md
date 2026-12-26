# Doors research notes

[Read the paper](https://protonk.github.io/doors/paper/) ·
[Play Unrolled](https://protonk.github.io/doors/) ·
[Browse the instruments](../instruments/README.md)

## Recovery and review

- [One flag per arrival](RECOVERY.md) constructs walks that hide a message
  in both disk histories and reveal it in the retries.
- [Which certificate did you ask for?](CERTIFICATES.md) changes the
  acceptance rule while keeping the numerical evidence fixed.
- [Reading the evidence results](FORMALIZATION.md#reading-the-evidence-results)
  connects the five-room example and the review of submitted answers to Lean.
- [Cantor the appraiser](CANTOR.md) omits the first room from the disk.
  [What reaches the reader?](SENSING.md) studies pooling and sparse messages.

## Geometry of walks

- [Reversal](REVERSAL.md) follows a walk from both gates and accounts for compulsory turns.
- [Reading a strip](STRIP.md) unrolls the disk and separates rooms from gaps.
  [Filling the disk](SOLID.md) asks how little space a walk can leave empty.
- [Fitting a curve](APPROXIMATION.md) leads to a construction for
  [mean square error](LIMIT.md) and a separate [worst-ray bound](UNIFORM.md).

## Arithmetic and experiments

- [Diagnostics](DIAGNOSTICS.md) follows inexact additions and ordered corner retries.
- [Julia](JULIA.md) sets out the arithmetic contract and the precision threshold.
  The [experiment guide](EXPERIMENTS.md) gives commands for individual walks.
- [The visual instruments](INSTRUMENTS.md) and [Three breaths, one echo](BREATH.md)
  describe the displays, the sound and how to reproduce them.

## Formalization and verification

- [Follow a claim](FORMALIZATION.md#follow-a-claim) from its identifier to
  a declaration, definitions and assumptions. [Proof gaps and repairs](PROOF-GAPS.md)
  records what changed under formalization.
- [Shared checks](../tests/README.md) compare implementations on portable cases.
  [Porting notes](PORTING.md) point to the coordinate and numerical conventions.
- [Earlier experiments](HISTORY.md) gives a pinned checkout and replay commands.

This directory also serves GitHub Pages. The [front page](index.html),
[figures](figures/) and [paper](paper/) live here so published links stay stable.
