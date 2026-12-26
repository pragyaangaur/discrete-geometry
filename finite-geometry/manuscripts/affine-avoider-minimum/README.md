# A direct sharp bound for binary affine avoiders

FG002. Contribution 08, printed pp. 45–47 of the 23 December 2026 research supplement prompted by Sascha Kurz. The sharp minimum is source-reported in Theorem 08.1(a) and its consequences. This manuscript develops a direct greedy-extension proof and a dimension proof of attainment, both formalized in Lean, without claiming priority for the mathematical statement or proof method.

Principal Lean declarations:

- `FiniteGeometry.AffineAvoiders.card_lower_bound`
- `FiniteGeometry.AffineAvoiders.exists_min_card_avoider`

The literal affine-flat predicate equivalence is `FiniteGeometry.AffineAvoiders.isAvoider_iff_slice_card_ne_one`. The general model uses a finite binary vector space and its actual submodules and dimensions. For `1 ≤ k ≤ dim V`, the minimum nonempty cardinality is `2^(dim V-k+1)`. The follow-up proof classifies every minimum-size avoider as an affine flat, via the exact occupancy of cosets of a maximal-rank isolating subspace and greedy extension of a prescribed direction. The principal declaration is `FiniteGeometry.AffineAvoiders.minimum_is_affine_flat`. A follow-up paired-hyperplane proof establishes that every nonempty avoider below 3·2^(dim V-k) is an affine flat and the exact second size when k≥2, with principal declarations `strict_gap_is_flat` and `second_avoider_size`. Classification at the second size remains pending.

Run `bash scripts/check_finite_geometry.sh` from the repository root. Research manuscript, pending independent mathematical and provenance review.
