# Link derivatives at a worst ratio for seven connected segments

[Paper 143](paper.pdf) excludes 3,174 of the 5,118 ternary classes in the weighted search of Paper 142. The 3,072 surviving pairs represent 1,944 classes. The argument concerns a maximum over weights and may change the prescribed lengths. The general comparison remains open.

## Replay

Run `python3 -B verify.py` with assertions enabled in this directory in the full collection. Only the standard library is needed. The verifier reads the ternary words from Paper 136 and the candidate pairs from Paper 142. It expands integer polynomials, checks each square subtraction and compares the resulting list with the archive.

The entries in `masks.json.gz` follow the full list of 22,129 ternary words. A zero supplies no certificate. The absolute value is a bit mask selecting indices 0 through 6 for the derivative sum. Positive entries use degree eleven. Negative entries include the squared Pfaffians and use degree thirteen. The two indices of each row in `remaining.json.gz` retain the incidence and ternary numbering of Paper 141.

[Item20LinkDerivatives.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20LinkDerivatives.lean) checks scalar implications and identities. The geometric reduction, skew matrix bound and enumeration require separate review.
