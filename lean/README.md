# Lean library

[Find declarations by paper number](theorems.json) · [Finite-geometry evidence](../finite-geometry/verification.json) · [Coverage and limits](../CLOSURE.md)

From the repository root, use the pinned toolchain through elan, Python 3 and ripgrep. Fetch Mathlib's cache once.

```sh
(cd lean/DiscreteGeometry && lake exe cache get)
```

Choose one library at a time. For convex hulls run `bash scripts/check_lean.sh`. For finite geometry run `bash scripts/check_finite_geometry.sh`. Both scripts check axiom reports. On a memory-constrained computer set `LEAN_NUM_THREADS=1` before starting the chosen command.

For a first review, compare [FG025](../finite-geometry/manuscripts/rank-metric-counterexample/paper.pdf) with [its Lean source](DiscreteGeometry/FiniteGeometry/RankMetricCounterexample.lean). Identify the field-size hypothesis, matrix dimensions and the two extension forms excluded. A successful compilation alone cannot establish that the statements agree.

For new proofs, import the module in the relevant library root and list the declarations in its axiom file. Record which claims remain outside Lean, including any external search.
