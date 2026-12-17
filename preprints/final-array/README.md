# Seven spatial segments of prescribed lengths and the last exceptional three-form

[Paper 147](paper.pdf) gives a proposed computer-assisted proof for seven arbitrary positive lengths in three dimensions. Section 9 excludes the last array of Paper 146 with one square. The original determinant proof remains available as a second check. Independent review of the entire reduction is pending. This concerns exactly seven segments in space. The general spatial problem for longer lists remains open.

Section 5 checks all 22,129 ternary words directly. Section 6 gives a second enumeration of the cut cases and a verification of all 638 quadratic contradictions in the 21 scalar step coordinates. Section 7 proves a sharp angle bound for any number of steps at an interior maximum of the weighted ratio. It gives a direct proof of strict supporting planes and bounds the ratio near the boundary before enumerating any cases. Section 8 derives the six-step input at fixed weights without assuming any shorter case. See the [complete replay instructions](../../docs/SEVEN_AUDIT.md) for both branches, the extra certificate archive and the independent arithmetic checks.

For the last array alone, run `python3 -B region.py` from this directory. This checks the exterior identities and all 4,351 coefficients left after subtracting the square. Section 10 gives the paired link test directly from the angle bound, including the equal-weight case.

Run `python3 -B verify.py` with Python 3.10 or later in this directory in the full collection. The standard library suffices. The verifier checks the exterior decomposition and the unit-weight symmetric matrix, calls the [Paper 146](../rank-two-defect/verify.py) polynomial constructor for the region bound, expands the determinant, reduces it by the arc cubic and bounds the negative tail by rational arithmetic. It does not rerun the preceding classification.

In the determinant code Y denotes the normalized variable λ. The variables L, R and X represent the scaled quantities L′, J′ and I′. Packed exponents use one byte per variable in order λ, F, G, x, y, t, q starting at the least significant byte.

[Item20FinalArray.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20FinalArray.lean) verifies the square completion, interval implication, minimization, radial and tangent estimates, skew-root criterion, tail comparison, boundary estimate and compact maximum argument under explicit hypotheses. It also checks the convex limit inequality, the obstruction to a linear kink and the scalar algebra of the angle bound. It proves the sharp six-weight Newton inequality by a sum of squares and checks the scalar steps of the rank-two improvement and the paired angle bounds. The full theorem is outside this formalization.

A [second exact computation](../../docs/SEVEN_AUDIT.md) covers Papers 143–147 and derives the matrix directly from the contraction. It requires python-flint.

## Weight restrictions in Section 10

At a hypothetical violating maximum, Theorem 5 bounds the omitted weight using only the list of outside weights. It gives 2r < m for omitted weight r and contributing weight m. Even after discarding the largest contributor, the remaining contributors outweigh all omissions. The proof uses the partial fractions of a cotangent sum. Theorem 6 forces repetition of the largest weight in a chain of three paired indices with nonzero central triple for a fixed form.

In Theorem 7 let k and z be the contributing weights left after discarding the largest contributor and then the second largest. With n outside weights left, r² < 3n²kz/(n²+2). Three is the best uniform constant implied by the outside weight test alone. Run [residual.py](residual.py) with `python3 -B residual.py` and Python-FLINT to check the four coefficient lists. Theorem 8 proves strict Schur concavity and gives 6r < 5k for six outside weights. If three of the six contribute, then 100r < 31m.

The scripts [majority.py](majority.py) and [tails.py](tails.py) reproduce polynomial checks from earlier revisions. Lean covers scalar identities from the earlier half-weight argument and the chain calculation. The new estimates are independent of the seven-step enumeration.

Theorem 5 also retains the product of the two paired weights. Write Y for the full squared comass of the increasing form and Z for its value after deleting the pair. The omitted weight satisfies r Y² < Z ((p+r) Y − m p a b), and the previous upper bound J on u r / m improves by the factor (1 − u a b / Y)². Lean checks the finite pole comparison and the algebra of both bounds in the normalized scale. The partial fraction expansion and the geometric hypotheses remain written arguments.
