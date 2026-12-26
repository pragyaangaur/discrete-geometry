# Polynomial moments and affine line partitions

FG012 formalizes the polynomial-moment obstruction of Contribution 09 (printed p. 49), then derives that a singleton set of exactly field-size q must be a whole affine line. The positive singleton count in an irreducible partition is consequently at least 2q. For the ternary three-space the explicit seven-line, six-singleton partition attains the bound. All principal claims are formalized in Lean within the literal affine parameterization model.

The source reports a three-direction construction with q(q−1) singleton points. The independently generated ternary construction has a different list of directions, and the manuscript makes no novelty claim for the ternary upper bound. Literature priority of the separating-polynomial implication is pending.

Run `python3 verify.py` to check the complete 27-point partition, all 117 affine lines, and every one of the 39 affine planes independently. The optional `search.py` reproduces a feasible partition with Z3. The fixed Lean witness and Python verifier are independent of the solver.
