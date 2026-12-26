# A strengthened singleton bound over prime fields

FG014 independently derives and fully formalizes the lower bound 3q for prime q ≥ 5 in affine three-space. A positive singleton set in a line-and-singleton partition must contain at least 3q points if it contains no whole affine line. This applies to irreducible partitions. In particular count ten in AG(3,5) is excluded. Attainment at fifteen is proved by the subsequent manuscript [FG015](../quintic-singleton-partition/paper.pdf) using a moment-guided exact-cover witness.

The proof uses the verified general moment theorem FG012, equal residues of plane intersections modulo the prime field size, a double count of ordered point pairs across normalized plane directions, and a forced split into two occupied planes of q singleton points each. Isolating one plane yields lower-degree moments; a separating product with two factors on five points and one factor for each remaining point proves the layer must be a full line.

Principal Lean theorem `FiniteGeometry.PrimeSingletons.prime_singletons_card_ge_three_field` has the literal finite-field affine partition hypothesis. The independent optional `python3 verify_quintic_layers.py` enumerates all 53,130 five-subsets in F5², confirming no noncollinear layer has all moments of total degree at most two zero. Literature priority for the stronger lower bound remains pending.
