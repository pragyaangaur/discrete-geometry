# Weighted frames and changes of attachment for seven connected segments

Paper 142 of the collection. The [manuscript](paper.pdf) treats the spatial seven-segment comparison for arbitrary prescribed lengths. A failure at one list would give a weighted frame maximum that fails at its own lengths. The exclusion list concerns this choice of maximum. It does not classify all maxima at fixed lengths.

## Reproduction

Run `python3 -B verify.py` from this directory in the full collection with assertions enabled and a C++17 compiler available as `c++` or through `CXX`. No Python packages or optimization software are needed. The script runs the five-variable polynomial checks, reconstructs the incidence representatives using Paper 141, checks exact positive linear combinations for both sides of each sign split and compares the resulting list with the archive. The polynomial check can also be run separately with `python3 -B polynomials.py`.

The input list is [Paper 141's remaining pairs](../tree-incidence/remaining.json.gz). For a complete replay of the earlier reductions run the checks of Papers 136 through 141 in order, following each directory's instructions.

## Data

Each position of `proofs.json.gz` corresponds to one input pair in order. The strings `extreme` and `interior` invoke the respective degree tests. The markers `missing` and `orientation` specify an absent hull neighbor in a branch or conflicting signs for a quadruple. A null entry keeps the pair. In `remaining.json.gz` the first index still refers to the full incidence list of Paper 141 and the second to the ternary list of Paper 136. Both start at zero.

A split node contains two step indices and two children. The children append the two reciprocal gradient rows with positive or negative sign respectively. A terminal node has marker `d` and a list of row identifiers with positive integer multipliers. Integer identifiers index the sorted distinct weak rows including the new incident comparisons, then the split rows in traversal order, then the strict rows of Paper 141. A string identifies a full signed ordering by its coefficient vector with one added to each entry. The verifier checks membership among all such vectors before using the comparison.

## Formal scope

[Item20Reattachment.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20Reattachment.lean) checks algebra for the height and planar bounds, the exchange comparison and parts of the worst-ratio argument. The weighted optimization, convex geometry, enumeration and full comparison remain outside these Lean proofs. No surviving pair is asserted to be realizable.
