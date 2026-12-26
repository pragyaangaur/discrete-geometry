# Cyclic symbol-window Plotkin bounds

FG021 independently formalizes the source-reported averaging bound in Contribution 35. The result applies to arbitrary finite alphabets and nonlinear codeword assignments, with actual cyclic windows of width b. For q^3 words and b=2, the verified bound is d(q²+q+1) ≤ n(q²+q).

The follow-up checks explicit linear generator matrices at every length 3 ≤ n ≤ q²+q+1 for q=2,3,5 (45 matrices). Each has minimum symbol-pair distance n−1. The distance lower bound, normalization and exact joining prove minimum length d+ceil(d/(q²+q)) for every d≥2 for these three alphabets. Independent generation and arithmetic verification are reproducible with `verify_pair_witnesses.py`. General prime-power alphabet attainment in Theorem 35.1 is pending.

Lean: `FiniteGeometry.WindowPlotkin`, `FiniteGeometry.PairCodes`, `FiniteGeometry.PairJoin`. Source: December 2026 supplement, printed pp. 158–159. No mathematical novelty claim.
