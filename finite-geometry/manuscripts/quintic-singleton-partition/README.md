# Fifteen singleton points in AG(3,5)

FG015 independently constructs an irreducible quintic line-and-singleton partition with exactly fifteen singleton points. The general prime-field 3q lower bound from FG014 proves optimality. The witness is a 22-line complement of three five-point layers selected using polynomial moment signatures.

The Lean module `FiniteGeometry.QuinticSingletons` checks the actual partition, every no-line and plane-crossing condition, and its sharp minimum via `fifteen_optimal`. Run `python3 verify.py` for the independent check of all 125 points, 775 affine lines, 155 affine planes and degree-three singleton moments. The optional `python3 search.py 40` reproduces the seeded signature search with Z3. The fixed witness and verifier require no solver.

The count fifteen is below the numerical value twenty of the source's three-direction formula at q=5. The witness uses unrestricted directions. Literature priority pending.
