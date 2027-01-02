# Counting maximum-volume polycubes in a fixed dimension

Nishchay Singh · [Paper](paper.pdf) · [K01](../../QUESTIONS.md#k01) · **Written proof, not reviewed by a human expert**

For fixed d and n ≥ d + 1, the number of maximum-volume polycubes with n cells, up to lattice symmetries, is a quasi-polynomial in n of degree 3(d − 1) with period dividing 2d.

**Conditional on [Paper 008](../perfect-polycubes/paper.pdf).** The proof uses its tree criterion (Theorem 1), which also awaits independent review. A [shape-by-shape check](https://github.com/pragyaangaur/discrete-geometry/pull/7) found no exception to the criterion for d = 3, n ≤ 12 and d = 4, n ≤ 10. That is evidence for those sizes only.

## Where each claim is supported

| Claim | Support |
|---|---|
| Quasi-polynomial, degree, period, growth rate | Written proof, Theorem 1. No Lean |
| At most 4k − 3 segments for k colours | Written proof, Lemma 4. Checked by `check_segments.py` for k ≤ 3, n ≤ 10 |
| Table of values | Computed by `formula_free.py`, whose correctness is tested but not proved |
| Explicit formulas for d = 3 | Interpolated from `formula_free.py`, using the degree bound. Checked by `check_growth.py` for 4 ≤ n ≤ 300 |
| L₂, …, L₅ = 2, 24, 752, 45120 | Computed by `check_growth.py` from `formula_fixed.py`, which is tested but not proved |

## Replay

Python 3.10+, standard library only. Run from this directory.

```sh
python3 -B test_formula.py                       # under a minute
python3 -B check_growth.py                       # a few seconds
python3 -B check_segments.py 10
python3 -B formula_free.py 3 20                  # c_3(1), ..., c_3(20)
python3 -B count_by_trees_parallel.py 3 13       # gives 2189
python3 -B count_by_trees_parallel.py 5 9        # about a minute, gives 4547
python3 -B count_by_trees_parallel.py 4 11 12    # a few minutes with 12 workers, gives 30542
```

Expected: `0 mismatches` on every comparison, and the largest segment counts 1, 5 and 9. `test_formula.py`, `check_growth.py` and `check_segments.py` exit with status 1 if a check fails.

`test_formula.py` compares with stored counts. Those for d = 3, n ≤ 12 and d = 4, n ≤ 10 come from [listing every polycube](../perfect-polycubes/independent-counts/) without using the criterion. The values for (d, n) = (3, 13), (4, 11) and d = 5 with n ≥ 7 come from `count_by_trees_parallel.py`, which assumes the criterion.

## Limits

No expert has reviewed the proof. The literature search on 29 December 2026 found no earlier statement of this theorem, but it was limited and no priority is claimed. There is no closed form for L_d, and the exact period is not determined for general d.

## AI assistance

Claude (Anthropic), working in Claude Code, found the statement, wrote the proof, programs and manuscript, and ran the checks.
