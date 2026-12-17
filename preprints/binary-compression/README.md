# Compression of binary determinant sums and a stronger variation bound for spatial paths

[Paper 148](paper.pdf) proves a stronger binary variation bound that permits opposite signs at every split in an explicit region. The block replacement theorem gives a direct route to the binary comparisons used for seven segments. Independent review is pending.

At a binary split the two mixed sums p and q may now contribute, for example, |p − q/3| or √3 |p − q|/2. The exact charge for (1, −1) in the new region is √3. Theorem 5 proves optimality of the region for the local quadratic estimate. Theorem 7 determines the exact variation region for splits into two pairs, giving 4/√5 for (1, −1). For arbitrary sizes, Theorem 8 places the optimal universal charge for (1, −1) between √3 and 2(√5104 − 1)/81. The exact universal charge remains open. The same maximizing arc still attains equality for every subdivision.

The proof uses the weighted arc formula of [Paper 028](../seven-segments-and-convex-arcs/paper.pdf). It supplies the discrete estimate of [Paper 107](../binary-subdivision-variation/paper.pdf) used in [Paper 137](../strict-spatial-cuts/paper.pdf) and [Paper 147](../final-array/paper.pdf). It does not require a finite search or the supporting inequalities of Papers 103–106.

[Item20BinaryCompression.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20BinaryCompression.lean) verifies twenty-nine algebraic steps. The angle inequalities, limiting argument, choice of subspace, exterior products and induction remain outside Lean. Build with `tectonic paper.tex`.

The [integer verifier](../../scripts/check_binary_example.py) checks the 42-step obstruction to coefficients (0.87, −0.87). Run `python3 scripts/check_binary_example.py` from the repository root. The squared relative excess is about 4.37 × 10⁻¹⁵, so the sign is checked exactly. The geometric proof uses the limiting argument of Lemma 6 and does not depend on the verifier.

## A four-step extension

Section 9 gives a replacement criterion for general pairs of a two-form and a three-form. Theorem 9 applies it to a modified sum on any path with at least five steps. For six or more steps the array lies outside the convex hull of all signed permutations of the binary arrays allowed in Theorem 1.

Run `python3 four.py` and `python3 separation.py` in this directory with assertions enabled. These standard-library checks expand the two bordered determinants and test all 11,520 normalized signed orders of six labels. The determinant identities and enumeration remain outside Lean.

## Arbitrary end blocks

Theorem 10 in Section 10 allows the three central steps to occur anywhere with at least one step on either side. It proves strict inequality for both signs of their determinant. This includes the boundary made by flipping one diagonal in each of two opposite fans at that triple.

Run [two.py](two.py) with `python3 -B two.py` and Python-FLINT installed, keeping [two.json](two.json) alongside it and assertions enabled. The verifier constructs both bordered determinants and checks the two polynomial certificates with exact integers. The calculator, angle argument and geometric proof remain outside Lean.

Corollary 12 permits both arrangements of the two flips. The same bound includes the sum of the optimal binary charges within each end block. The verifier checks the second pattern by expanding its determinants and comparing them to those of the first after exchanging two weights and reversing the central sign.
