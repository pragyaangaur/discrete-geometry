# Formal optimality of five optical orthogonal codes

FG004, Contribution 32 of the private supplement dated 23 December 2026. Four witnesses (143, 144, 162 and 167) are supplied by the supplement and independently verified here. The supplement reports that 146 is settled in the original volume, but the witness is not printed in the supplement. We independently found a witness by a deterministic seeded simulated-annealing search adapting the source's length-144 code. We do not claim novelty of the parameter value or priority of the witness.

Lean proves the general correlation/difference equivalence, the difference-counting upper bound, and exact optimality at all five lengths. The principal declarations are `FiniteGeometry.OpticalCodes.code143_optimal`, `code144_optimal`, `code146_optimal`, `code162_optimal` and `code167_optimal` in that namespace; `difference_injective_iff_correlation` connects the finite difference model to correlation.

Run `bash scripts/check_finite_geometry.sh` from repository root, and `python3 finite-geometry/manuscripts/optical-orthogonal-codes/verify.py` for independent direct difference and correlation checks. `search146.cpp` is the bounded witness search, reproducible using a C++17 compiler (`clang++ -O3 -std=c++17 search146.cpp -o search146`). The checked witness is included in the paper and verifier, so rerunning the search is unnecessary for validity.

Research manuscript pending independent mathematical and priority review.
