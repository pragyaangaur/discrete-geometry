# Quadratic products of signed arc comparisons for seven spatial segments

Paper 140 concerns the doubled branch of the seven-step reduction. Run the checkers of Papers 136 through 138 first, then run `python3 -B verify.py` here with assertions enabled. The supplementary proof checker needs only the Python standard library. Compile the paper with `tectonic paper.tex`.

The 10,272 slots of `products.json.gz` retain the doubled indices of Paper 136. A surviving index requires null entries in Paper 137, the doubled array of Paper 138 and this file. A proof is a list of triples in the quadratic format of Paper 137. A list in the second field represents the 35 coefficients of a signed order, in lexicographic triple order with signs given directly. Multiply the row indexed by the first field by the volume minus this signed order. The final field is the integer multiplier.

[Item20ArcProducts.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20ArcProducts.lean) checks algebraic steps in evaluating quadratic identities. The geometric hypotheses and the computation require independent review.
