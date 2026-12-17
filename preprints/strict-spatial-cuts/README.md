# Strict supporting planes and doubled coefficients for seven connected segments

Paper 137 refines the doubled part of Paper 136. First run the checker in [seven-spatial-cuts](../seven-spatial-cuts/README.md). Then run `python3 verify.py` here, with assertions enabled. Only the standard library is required. Typeset with `tectonic paper.tex`.

The gzip file contains a JSON array aligned with the doubled cases in Paper 136. Null marks a surviving index. A linear proof starts with `l`, followed by a binary tree. Internal nodes give the two indices and positive and negative branches. Leaves give `d` and pairs of row selectors and positive integer multipliers. Integer selectors index sorted weak cut and interchange rows, then branch rows, then the two diagonal lists, volume and sorted strict orientation rows. A digit string encodes a signed ordering by its coefficients plus one. A list encodes signed labels plus or minus 1 through 7 followed by preorder triples of split offset from the start of the entire list and two coefficients. Blocks of size at most two require no instruction. Unused spaces are zero.

Quadratic proofs start with `q` and use triples of two row indices and a multiplier. Rows start with the strict lists, then weak rows. A first index of -1 selects a reciprocal product by lexicographic pair number. A first index of -2 selects a signed multiple of a Plücker relation sorted after making its first nonzero entry positive. The solver is unnecessary for verification.

[Item20DoubleCuts.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20DoubleCuts.lean) proves the determinant identity and supporting scalar statements. The archive verification and geometric proof are separate. Independent review remains pending.
