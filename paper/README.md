# Doors · Recovery and review of minimum disk histories

[Read online](https://protonk.github.io/doors/paper/) ·
[Download the PDF](../docs/paper/doors.pdf) ·
[Inspect the Lean statements](https://protonk.github.io/doors/paper/proofs.html)

Edit [doors.xml](doors.xml) for both editions. Each section occupies one
printed page. Each `claim` or `proof` cites identifiers from the
[claim registry](../lean/claims.json). The HTML links to types read from
Lean, with links into the source for definitions, statements and proofs.
The PDF links directly to the declarations. Both pin the source to the
last commit affecting `lean/`.

## Rebuild

Start with the [pinned Lean project](../docs/FORMALIZATION.md) in a clean
Git checkout with the Lean history available. Run from the repository root.
Only the typesetting step needs ReportLab. The figures use the Python
reference for the room positions, disks and contacts.

```sh
python3 -m venv /tmp/doors-paper
/tmp/doors-paper/bin/python -m pip install reportlab==4.4.9
/tmp/doors-paper/bin/python paper/build.py
python3 -m unittest tests.test_paper tests.test_evidence
```

The builder runs the one-worker Lean inspection used by
[claims.py](../tools/claims.py) and checks each citation. It writes
`index.html`, `proofs.html` and `doors.pdf` under `docs/paper/`. The style
sheet lives beside them. The browser edition works directly from disk.

For the full audit, including kernel replay and the Python and Julia
comparisons, run `tools/check_formalization.sh`. To inspect one example
of the distinction between an assumption and an axiom, compare
`python3 tools/claims.py show CRT-019` with
`python3 tools/claims.py show CRT-018`. The former is a proof with an
explicit hypothesis. The latter records the external number theory.
