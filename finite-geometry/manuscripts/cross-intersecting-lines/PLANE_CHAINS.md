# Independent verification of the plane-chain computation

Contribution 17, Proposition 17.2, printed p. 109. Run:

```sh
python3 verify_plane_chains.py
```

The verifier enumerates the 651 lines, 1395 planes and 651 four-dimensional
subspaces of the six-dimensional binary vector space. A mask represents the
nonzero vectors of a subspace. Start with the zero space and extend each
subspace by each vector outside it, taking the union with its translate.
Every subspace of dimension k+1 has a dimension-k subspace and an
independent vector, so this enumerates all subspaces without omissions.

A pairwise-intersecting plane family with zero common intersection contains
a chain of at most four planes with strictly decreasing common intersection
dimension: pick any plane, then successively choose a member excluding
some nonzero vector of the current intersection. The first pair is distinct
and has common vector dimension 1 or 2. By choosing a basis of their
intersection, extending it to bases of each plane, and then extending the
union to an ambient basis, any ordered first pair is equivalent under
GL(6,2) to one of the two pairs in the verifier.

For each normalized pair, the code enumerates every possible third plane
meeting both and strictly reducing their common intersection. If that
intersection is zero, the chain ends. Otherwise it is one-dimensional,
so a fourth plane meeting all three and avoiding their common point
completes the chain. For each chain the line-incidence masks intersected
by the verifier give exactly the lines meeting every plane. The exact
histograms of counts are:

| Lines meeting chain | First pair intersection dimension 1 | Dimension 2 |
|---:|---:|---:|
| 9 | 0 | 18432 |
| 15 | 0 | 55296 |
| 17 | 0 | 6912 |
| 19 | 288 | 24000 |
| 23 | 0 | 7488 |
| 27 | 72 | 0 |
| 31 | 48 | 192 |
| 35 | 0 | 96 |

Every case with more than 31 lines has exactly 35, and its complete set
of meeting lines is the set of all lines of a four-space. Independently,
a plane outside a fixed four-space meets either 7 or 19 of its 35 lines
(960 and 420 cases respectively). The same holds for every four-space by
linear transport.

In the tau=3 proof, if a point lies on more than 31 family members, their
images modulo that point must be among the lines of an exceptional
four-space. Every family member avoiding the point has image meeting all
at least 32 of these lines, and consequently that image lies in the
four-space. Members through the point lie in its five-dimensional
preimage as well. Thus the entire family is contained in a five-space,
with only 155 three-spaces. Otherwise all point degrees are at most 31.
The ordered-pair incidence count gives
`7m + m(m-1) <= sum d_P^2 <= 31*7m`, hence `m <= 211`
for nonempty families. This confirms the remaining computational input
of Proposition 17.2; FG020 supplies the tau=2 cross-intersection bound.

The checker also verifies the 31 exact integer inequalities in the
chromatic lower-bound argument. The reductions and plane enumeration are
currently mathematically justified with independent exact Python
verification. The full proposition and chromatic theorem are still
pending Lean formalization. The source's result and its computation are
credited to the supplement.

The supporting Lean module `FiniteGeometry.KneserIncidence` now proves both first and second point-degree moment identities, the abstract seven-point-family bound under degree at most 31, and the exact chromatic inequalities. The plane-chain computation itself remains independently checked in Python.
