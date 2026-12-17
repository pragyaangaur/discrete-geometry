# Tree incidence and ternary determinant forms for seven spatial segments

Paper 141 studies the ternary branch. It records all surviving pairs, since a proof for one tree and sphere need not apply to a different pair giving the same determinant form.

Run the checkers of Papers 136 through 139 first. Run `python3 -B verify.py` with assertions enabled, a C++17 compiler and a 64-bit system. The compiler defaults to `c++` and can be specified with `CXX`. Only standard Python modules are required. Compile the manuscript with `tectonic paper.tex`.

The verifier calls Paper 136's generator and reconstructs a list of 56,593 orbits over Paper 138's remaining ternary classes. It compares labelled counts with orbit sizes for each class. Each line contains the original Paper 136 class index, tree number, face count and ordered triples. The zero-based line number is the pair index. To regenerate this list in Python use `parents, rows = verify.rebuild(verify.HERE.parent)` after importing `verify` in this directory.

The entries of `proofs.json.gz` align with the reconstructed rows. A non-null entry is a linear proof tree as in Paper 137. The checker in `identity.py` uses its linear rules with coefficient magnitude one. A null entry may have a previous mixture proof or be a hull edge path. The file `remaining.json.gz` contains just the outstanding pairs, as arrays of pair index and class index. Every pair over a class must be excluded to remove the class.

[Item20Incidence.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20Incidence.lean) checks the leaf identity, its sign consequence and the counting arguments. The geometric hypotheses and enumeration require independent review.
