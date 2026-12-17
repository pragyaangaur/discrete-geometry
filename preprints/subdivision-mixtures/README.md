# Convex combinations of binary subdivisions for seven spatial segments

Paper 139 tests the ternary list using the variation theorem of Paper 107. The doubled cases require separate arguments.

Run the checkers for Papers 136 through 138 in order and then run `python3 -B verify.py` here with assertions enabled. The new checker uses only standard Python integer arithmetic. Compile with `tectonic paper.tex`.

The array in `mixtures.json.gz` uses the original ternary indices of Paper 136. Each proof contains pairs of a positive integer weight and a 25-integer subdivision code. The first seven entries are signed labels from one to seven. The rest are preorder triples giving the number of positions before the right child in the whole order and the two mixed coefficients. Intervals of size at most two have no instruction. Padding is zero. Null denotes no new certificate. For the surviving list require null both here and in the ternary array in Paper 138.

[Item20SubdivisionMixtures.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20SubdivisionMixtures.lean) checks the recursive bound and the conditional mixture argument. The geometry and archive check require independent review.
