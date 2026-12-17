# Compressing three directions in a weighted determinant comparison for spatial paths

[Paper 151](paper.pdf) replaces three directions by two for a block with matching exterior coefficients. A cubic estimate allows parameters beyond the range of two real weights. A separate argument splits the weights between two competing pairs. Fifteen words from [Paper 150](../axial-trace/paper.pdf) pass and ten more averages follow. This leaves 40 of 23,391 disk pairs, represented by [12 direct words](remaining.txt) and eight averages.

Run `python3 virtual.py`, `python3 replay.py` and `python3 replaysector.py` here with Python-FLINT and assertions enabled. The first checks the ratio, square certificates and disk count. The second also runs Paper 149's cross-check on import and recomputes the new polynomials with square-root weights.

The third checks the gap substitutions and rotated restrictions for the two-pair argument.

[Lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20Virtual.lean) covers six supporting scalar results. The geometric reduction and finite certificates await independent review. Arbitrary eight-step paths remain open.
