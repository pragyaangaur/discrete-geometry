# Formal optimality of a cyclic permutation code of size 35

FG005 independently formalizes Contribution 33's optimum for the Chebyshev distance-four code of permutations on seven symbols. The five orbit representatives are from the source. The direct upper-bound proof maps each permutation to the four positions of its smallest four symbols. The exact parameter value is source-reported, and no publication priority is claimed.

Principal declaration: `FiniteGeometry.PermutationCodes.exists_optimal_cyclic_code`, certifying the actual permutation-code property, size 35, invariance under every position rotation, and optimality against arbitrary codes. `upper_bound` and `code_valid` prove the two directions separately.

Run `bash scripts/check_finite_geometry.sh` from repository root, and `python3 finite-geometry/manuscripts/chebyshev-permutation-codes/verify.py` for the independent exact check. Research manuscript awaiting independent mathematical and provenance review.
