# A rank-two defect estimate and one remaining tree and sphere for seven spatial segments

[Paper 146](paper.pdf) excludes 172 of the 173 classes from Paper 145. The only remaining candidate is pair 28530, class 13005. Its tree is a six-step path with an extra leaf. Neither the existence of a violation nor the full seven-step comparison follows from this reduction.

Run `python3 -B verify.py` in this directory in the full collection. Only the standard library is required. The verifier calls rankcheck.py for polynomial identities in twenty variables, reads the words of Paper 136 and pairs of Paper 145, and checks nonnegativity by exact arithmetic. It also compares the last array with both the face expansion and the path formula.

Each row in amgm.json.gz gives the ternary index, mode and a list of allocations. Modes 1 and 2 use the original degree-nine and degree-twelve tests. Modes 3 and 4 use their rank-two variants. Modes 5 and 6 subtract the first and second explicit squares in the paper from the degree-twelve rank-two test. Each allocation contains the target exponent, a common denominator and a list of source exponents with positive numerators. Exponents in the weights are packed in base sixteen with the first weight least significant. The one row of remaining.json.gz keeps the original pair and class numbers.

[Item20RankTwo.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20RankTwo.lean) checks six scalar steps. The geometric and Clifford arguments and the certificate replay remain outside Lean.
