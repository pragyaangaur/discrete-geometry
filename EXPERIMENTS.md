# Experiments and certificates

Run each example from the repository root with Python 3. Keep assertions enabled.

| Question | Command | What to check |
|---|---|---|
| [K01](QUESTIONS.md#k01) | `python3 -B preprints/polycube-count-growth/test_formula.py` | Polycube counts from the growth formula against listed and published values |
| [F42](QUESTIONS.md#f42) | `python3 finite-geometry/manuscripts/identifying-code-seven/verify.py` | Witness sizes 34 and 47, coverage and distinct identifiers |
| [F16](QUESTIONS.md#f16) | `python3 finite-geometry/manuscripts/grassmann-resolving/verify.py` | Distinct distance signatures for 2,667 lines |
| [K04](QUESTIONS.md#k04) | `python3 preprints/strict-spatial-cuts/verify.py` | Linear and quadratic exclusions within the geometric reduction |
| [F18](QUESTIONS.md#f18) | `(cd finite-geometry/manuscripts/binary-regular-q-graph-nonexistence && python3 verify.py)` | Regenerate the formula and replay the RUP refutation. This larger check runs outside Lean. |
| [K01](QUESTIONS.md#k01) | `python3 -B preprints/perfect-polycubes/independent-counts/run.py` | Exhaustive maximiser counts for d = 3, n ≤ 10 and d = 4, n ≤ 8. Needs a C compiler. |
| [K01](QUESTIONS.md#k01) | `python3 -B preprints/perfect-polycubes/shapewise-check/run.py` | Volume maximality and the tree criterion agree for every polycube with d = 3, n ≤ 10 and d = 4, n ≤ 8. Needs a C compiler. |

## Search records

[Covering arrays](finite-geometry/experiments/covering-arrays/) · [Resolving sets](finite-geometry/experiments/grassmann-resolving/) · [Identifying codes](finite-geometry/experiments/identifying-minima/) · [Optical codes](finite-geometry/experiments/weight-six-optical/)

A bounded search that finds no witness leaves the existence question undecided. Include the generator, parameter range, random seed, stopping rule and an independent checker for any proposed witness.
