# Earlier experiments

The [original checkout](https://github.com/Protonk/doors/tree/adc45c72050b4d7c3489455b19764b9b4ac70f46)
preserves three exploratory programs, their drawing code and the tests for
those drawings. The tag `experiments-2026-12-26` names that revision.

| Question | Program in that checkout | What remains here |
|---|---|---|
| Which walks of equal diameter leave the most gaps? | [compare](https://github.com/Protonk/doors/blob/adc45c72050b4d7c3489455b19764b9b4ac70f46/examples/compare.py) | [Strip geometry](STRIP.md) and exact area comparisons |
| Does a table of offsets improve a broken line? | [approximate](https://github.com/Protonk/doors/blob/adc45c72050b4d7c3489455b19764b9b4ac70f46/examples/approximate.py) | [Fits and numerical limits](APPROXIMATION.md) and the reference scorer |
| Which short walk comes closest to the Mitchell curve? | [search](https://github.com/Protonk/doors/blob/adc45c72050b4d7c3489455b19764b9b4ac70f46/examples/search.py) | The profile catalog, [Julia search](JULIA.md#other-entry-points) and [direct construction](LIMIT.md) |

## Replay

From a clone with tags, create a separate working directory. The old
programs write drawings to the directory where they run. Python 3.8 or
later with its standard library suffices.

```sh
git worktree add --detach ../doors-experiments experiments-2026-12-26
cd ../doors-experiments
python3 -m examples.compare 8 11
python3 -m examples.approximate 32 --seed 42
python3 -m examples.search 9
```

The [original experiment guide](https://github.com/Protonk/doors/blob/adc45c72050b4d7c3489455b19764b9b4ac70f46/docs/EXPERIMENTS.md)
gives the other options. The [current guide](EXPERIMENTS.md) covers the
experiments maintained on `main`.
