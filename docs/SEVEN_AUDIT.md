# Seven spatial segments — verification record

The proposed comparison for seven prescribed positive lengths in three dimensions is in [Paper 147](../preprints/final-array/paper.pdf). This record separates the computations replayed here from the hypotheses supplied by the earlier geometric arguments. The joint proof still awaits independent mathematical review.

## Direct verification from the cut reduction

Section 5 of [Paper 147](../preprints/final-array/paper.pdf) gives a shorter proof. The first command checks the six-step input to the boundary argument. The next two start with the seven-step cut enumeration and check both branches. Use Python 3.10 or later, python-flint 0.9.0 and a 64-bit C++17 compiler. Run from the repository root with assertions enabled.

```sh
python3 -B scripts/check_six_direct.py
python3 -B scripts/check_seven_cuts.py
python3 -B scripts/check_seven_direct.py --skip-determinant
```

### Six-step comparison

Section 8 applies the supporting-plane lemma of Section 7 at fixed positive weights. The six-step enumeration permits inactive labels of degree two, so it needs neither the five-step theorem nor a maximum over weight space. The [six-step checker](../scripts/check_six_direct.py) imports no earlier verification code. It reads only [linear proofs](../preprints/six-segment-cuts/proofs.json), [ternary representatives](../preprints/six-arbitrary-spatial-lengths/classes.json) and [square subtractions](../preprints/six-arbitrary-spatial-lengths/direct.json).

The checker tests all graphs with the requisite edge count on each active set and uses triangles with connected complement as faces. It verifies 40,097 pairs, all 121 leaves for the 112 doubled cases and coverage of the 1,382 ternary representatives. Exterior multiplication in the six square roots of the weights yields the two invariants directly. The first polynomial test covers 1,362 classes and the second covers another 17. The three remaining classes use 42 squared differences. Separate negative tests rejected a duplicate class, a changed linear multiplier, a malformed split and a corrupted square in each of those three classes.

The original [Paper 059 direct check](../preprints/six-arbitrary-spatial-lengths/direct.py) produced the same coverage and polynomial counts. The new verification also checks the symbolic normal-form identities. Existence of a maximizing triple and its reduction by rotations are written arguments. The six-variable Newton inequality is proved in Lean.

### Seven-step comparison

The [first seven-step script](../scripts/check_seven_cuts.py) uses the original generators in [Paper 136](../preprints/seven-spatial-cuts/README.md). From 23 trees and 275,226 labelled spheres the cut tests keep 2,151,249 pairs. Of these, 25,584 have a doubled coefficient. The script repeats the orbit calculation and compares the complete 10,272 representatives, then runs the doubled checks of [137](../preprints/strict-spatial-cuts/README.md), [138](../preprints/signed-arc-mixtures/README.md) and [140](../preprints/quadratic-arc-products/README.md). No doubled case survives.

For the ternary branch the first script takes the generated 108,759 signed classes and the proposed exclusions from the C++ program. It reconstructs the degree-nine polynomial over the integers for each of the 86,630 exclusions, computing Pfaffians by exterior powers. It subtracts all 4,568 claimed squares and checks the coefficients. The sorted residual list must agree exactly with the original archive.

The [second seven-step script](../scripts/check_seven_direct.py) reads only that ternary list and [the direct certificates](../preprints/final-array/direct.json.gz). It has no input from the incidence or attachment classifications. Each position is a list starting with one of these tags.

| Tag | Words | Remaining fields |
|---|---:|---|
| pair | 4,972 | None. Search all pairs for the obstruction of Paper 144. |
| link | 3,222 | Signed subset mask of Paper 143. Negative selects the Pfaffian bound. |
| square | 13,696 | Defect test mode. The verifier computes square transfers greedily. |
| mean | 231 | Test mode and rational allocations in [Paper 146’s format](../preprints/rank-two-defect/README.md). |
| mixture | 7 | Positive integer weights and signed orders of length seven or [subdivision codes](../preprints/subdivision-mixtures/README.md) of length 25. |
| contraction | 1 | None. The archived tag identifies class 13005. Section 9 verifies it with one square. |

The link and pair tests apply at a maximum over weights. The proof in Section 5 derives the required stationarity and boundary control directly. To see why the maximum argument works even where the denominator vanishes, order the normalized weights and take the continuous error $20\sqrt{w_4/w_1}$. For any attained ratio $1+\delta>1$, restrict to the compact set where this error is at least $\delta$. It contains the starting point and every point with larger ratio, and excludes all zero denominators. The Lean lemma `interior_maximum` checks this compactness argument under the stated continuity and inequality hypotheses.

### Short proof of the last case

Section 9 keeps the contribution from the principal minors entirely in the four-dimensional complement. The exterior square of the indefinite rank-two matrix is negative of a rank-one positive matrix. Its complementary diagonal block and the mixed block are therefore controlled by the same unit bivector. Completing a square replaces the coefficient of X in the earlier defect estimate by 3/2. The new degree-twelve test gains 72 times E times X.

The [standard-library verification](../preprints/final-array/region.py) expands in square roots of weights and derives X from the two vectors. The [FLINT verification](../scripts/check_seven_defects.py) works in the original weights and sums principal minors. After subtracting the single square, both computations agreed on every one of 4,351 nonzero coefficients. The minimum is 72. Separate checks rejected changes to the correction, the linear combination in the square and its multiplier.

Run `python3 -B preprints/final-array/region.py` for this case alone. Omit `--skip-determinant` from the seven-step direct command to run both the single square and the original contraction calculation. The flag skips only the alternative proof of class 13005.

The mathematical completeness of the enumeration and the geometric reductions remain subjects for review. Sections 5–10 give the direct route, including the six-step comparison, the defect estimates and both link tests. The external analytic inputs are the arc formula in [Paper 028](../preprints/seven-segments-and-convex-arcs/paper.pdf) and the discrete binary bound proved from it in [Paper 148](../preprints/binary-compression/paper.pdf). The original route used [Paper 107](../preprints/binary-subdivision-variation/paper.pdf) and its prerequisites.

For a standard-library cross-check of the ternary step run `python3 -B scripts/check_seven_portable.py`. This uses the original paper modules for the polynomial, link and mixture tests and runs the final array verifier. It accepts the same archive.

## Independent coverage and doubled certificates

The seven-step cut command above automatically runs two additional checks described in Section 6. The [coverage checker](../scripts/seven_coverage.cpp) takes only the parent lists, proposed signed representatives and doubled cases from the original calculation. Permuting the 23 trees gives all 262,144 labelled trees. Starting from the tetrahedron, it replaces disks of up to three triangles by cones on their boundaries. The resulting labelled sphere counts on fixed sets of four through eight vertices are 1, 10, 195, 5,712 and 223,440. It uses sets of triangular faces throughout, including in the automorphism check.

For each oriented face the checker selects one edge from each root path and sums the signed contributions. For ternary arrays it tries all 128 sign vectors explicitly. It stores all tied orders of each candidate representative under the sorted pair counts and verifies that the resulting keys are disjoint across representatives. Every surviving tree and sphere pair matches a class or a doubled orbit. Every class is used, and the union of doubled orbits agrees exactly with the 25,584 labelled doubled cases.

The [doubled verifier](../scripts/check_seven_doubled.py) can also run separately with Python 3.10 or later and no third-party packages. It reconstructs the inequalities and checks 9,634 linear contradictions with 775 splits and 10,409 leaves. For the remaining 638 certificates it discards the supplied Plücker corrections and substitutes the six determinant terms for each minor. Each positive combination must vanish identically in the 21 scalar coordinates. Two bits per exponent suffice because a coordinate occurs at most once per determinant and each product contains only two determinants. This also checks the 9,062 signed arc products.

A separate run with undefined-behavior checks enabled passed. Negative tests rejected duplicate tree, class and doubled representatives, altered linear and quadratic multipliers, and an inadmissible subdivision coefficient pair.

## Exact replay from the 8,742 pairs

Run the following from the repository root with Python 3.10 or later and python-flint (tested with 0.9.0). Keep assertions enabled.

```sh
python3 -B scripts/check_seven_defects.py
```

The [second implementation](../scripts/check_seven_defects.py) uses FLINT integer multivariate polynomials, ordinary exponent tuples and rational arithmetic. It imports no paper verifier. It reads the words from [Paper 136](../preprints/seven-spatial-cuts/README.md), the input pairs from [Paper 142](../preprints/weighted-reattachment/README.md), and subsequent certificate choices and output lists. Each output list is compared in order, retaining both indices.

| Stage | What the replay checks | Pairs left | Classes left |
|---|---|---:|---:|
| Input from 142 | Starting counts | 8,742 | 5,118 |
| [143](../preprints/link-derivatives/paper.pdf) | Differentiate the three symmetric polynomials, square exterior links for Pfaffians, verify 276 square subtractions | 3,072 | 1,944 |
| [144](../preprints/paired-links/paper.pdf) | Check proportional restrictions and count common triples | 2,235 | 1,470 |
| [145](../preprints/clifford-defect/paper.pdf) | Reconstruct the defect tests and subtract 2,158 squares | 259 | 173 |
| [146](../preprints/rank-two-defect/paper.pdf) | Check rank where required and 2,273 weighted arithmetic–geometric mean allocations | 1 | 1 |
| [147](../preprints/final-array/paper.pdf) | Check the single square, localization and contraction determinant for class 13005 | 0 | 0 |

### Defect calculations

For a blade indexed by a set of axes, the squared norm is the product of those weights. The Clifford generators square to minus their weights. Each stripped contraction therefore needs one extra square root of the removed weight in orthonormal coordinates. In the trace of the squared contraction matrix these factors occur in pairs. For the symmetric matrix of exterior products, the two stripped indices supply the two square roots and the volume blade supplies the square root of the product of all weights. These rules compute the invariants directly in the seven weights.

The rank test locates a negative principal minor of order two and checks a zero Schur complement by cross multiplication. In a separate ring with twenty indeterminates the replay checks both final trace expansions directly against the original defect, including the mixed block, its minors and the scalar trace correction. It does not impose rank two on the generic frame. The spectral estimates and the passage from an indefinite rank-two matrix to bounds on its exterior square are analytic steps in Papers 145 and 146.

### Alternative contraction proof

The adapted orthogonal middle covectors are $R,\sqrt p H_1,\sqrt{q/p}H_2$, with squared norms $1,p,q/p$. In this basis the middle area form has coefficients one on the first two and the last two covectors. This follows by resolving it into the part containing $R$ and the orthogonal remainder of squared norm $q$, choosing the two signs accordingly. The verifier checks the original word and both area norms. It contracts the adapted form, verifies that the exterior cube vanishes and computes the retained component of the exterior square.

The code obtains the matrix by taking half the Hessian of the tangent lower bound. It restores the three diagonal terms with denominators after row scaling. It expands by permutations and reads the coefficients of the scaled cubic from a product in a fresh variable. All 45,126 determinant coefficients and all 166,687 reduced coefficients agreed with the paper verifier in a separate comparison. Subtracting the claimed leading polynomial leaves terms bounded by the rational tail test in Paper 147.

For a check on the last analytic step, the local bounds give $F<1/250$, $G<F/200$, and $a,b<1/100$. With the notation of Paper 147 the last four scaled diagonal entries exceed 0.8 and the sum of absolute off-diagonal entries in each of these rows **within that block** is below 0.1. Positive row scaling of a symmetric block is similar to a symmetric congruence, so diagonal dominance puts the original block above zero. The positive determinant then gives a positive scalar Schur complement.

## Geometry before enumeration

Section 7 of [Paper 147](../preprints/final-array/paper.pdf) gives an alternative order of proof. Collapsing the largest-weight edge costs at most the six-step bound. Stretching it controls the remaining slope by projected areas. The resulting boundary estimate in Section 5 therefore holds before any test on the coefficients. Interior attainment uses the six-step comparison and continuity as before.

At a weighted maximum the Gram determinant gives a smooth upper bound touching six times the volume. A fourth label on a supporting plane would force a linear increase in the symmetric second difference by the visible pyramid formula. The angular inequality then applies at an interior ratio maximum. It treats unequal weights by exchanging them and equal weights by computing the second variation of the two angles. This excludes parallel steps and forces all labels of tree degree one or two to be extreme. Together with cut separation this gives the hypotheses for the enumerator. These steps remain written geometry, with supporting Lean lemmas on the scalar inequalities and convex limit.

## Remaining scope

The smaller replay starts after the geometric and combinatorial reductions through Paper 142. It assumes that a violation produces an interior maximum of the weighted ratio with the stated gradient conditions and a locally fixed face polynomial. It also uses the earlier comparison for six steps and the weighted arc formula. The analytic inequalities, the preceding classification and the complete theorem are outside this computational check. Lean checks supporting statements as recorded in the [manifest](../lean/theorems.json).
