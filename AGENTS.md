# Working on Doors

Use one Lean worker on this project, especially for kernel replay. From
`lean/`, run `LEAN_NUM_THREADS=1 lake env leanchecker Doors` after building.
Parallel replay can load many copies of Mathlib and exhaust memory.

From the repository root, `tools/check_formalization.sh` runs the claim
audit, replay and portable cases with one worker. See
[the formalization map](docs/FORMALIZATION.md) for setup and scope.
