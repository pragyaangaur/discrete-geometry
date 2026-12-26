# Punctured parabola capsets

FG023 proves the entire reciprocal-coefficient discriminant criterion for punctured parabola families over characteristic-three fields with nonzero coefficients and nonzero pairwise sums. The Lean proof includes constant triples, repeated coefficients, zero discriminants, and recovery of nonzero point coordinates from a square root. This covers the algebraic reduction used for Theorem 07.1's nonzero trace fibres. The full trace character characterization is verified in the follow-up module TraceCapsets, including Euler exponent and parity, nonzero trace-fibre pairs, and repeated coefficient triples. TraceFibreCount proves a field-level equivalence and exact admissible coefficient count (3^h+1)/2 for every positive h and nonzero subfield trace value. Small cap maxima and orbit rank remain pending.

Lean: `FiniteGeometry.PuncturedParabolas`.
