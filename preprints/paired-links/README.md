# Paired links and a two-weight variation for seven connected segments

[Paper 144](paper.pdf) shows that two indices whose links agree up to sign after deleting one another must occur together in at least three nonzero triples at a worst violation. This eliminates 837 pairs from Paper 143, leaving 2,235 pairs over 1,470 ternary classes. The comparison for all prescribed lengths remains open.

Run `python3 -B verify.py` in this directory in the full collection. The standard library suffices. The verifier reads the ternary words from Paper 136 and the remaining pairs from Paper 143, tests every class and compares the complete ordered output with `remaining.json.gz`. Each row retains the incidence and ternary indices of Paper 141.

[Item20PairedLinks.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20PairedLinks.lean) checks algebraic identities, a threshold implication and two derivatives. The geometric variation, angle inequalities and finite search are outside the formalization.
