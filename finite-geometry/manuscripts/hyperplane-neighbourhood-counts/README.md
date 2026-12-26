# Hyperplane neighbourhood counts

FG019 verifies Proposition 18.2 of Contribution 18 over arbitrary finite fields and dimensions, using the literal projectivization of the ambient vector space and subspace-valued neighbourhoods. If each neighbourhood has dimension d=k+1, a hyperplane contains exactly the q-integer [n-d]_q=[n-k-1]_q neighbourhoods, counted by centres.

The more general subspace intersection-sum identity is proved by `FiniteGeometry.HyperplaneNeighbourhoods.sum_intersection_count`. The principal declaration `hyperplane_neighbourhood_count` proves the exact count. All principal proofs use standard Lean axioms. The source formula is credited to the supplement; no priority claim.
