# Independent formal verification of two identifying codes

The manuscript records Lean verification of the two concrete constructions in Contribution 42 (printed p. 176) of the 23 December 2026 supplement prompted by Sascha Kurz. The codewords come from the supplement. The independent formal verification and standalone Python check are this programme's contributions.

Principal Lean declarations (actual Hamming graph model):

- `FiniteGeometry.IdentifyingCodes.exists_identifying_five`
- `FiniteGeometry.IdentifyingCodes.exists_identifying_six`

The statements prove exact witness cardinalities 23 and 35 and both domination and separation. They do not assert that either witness is minimum. The smaller-code and alphabet-seven questions remain open in the source.

Reproduce with the pinned Lean project using `bash scripts/check_finite_geometry.sh` from the repository root, and the independent checker `python3 finite-geometry/manuscripts/identifying-codes/verify.py`.

Research manuscript, pending independent mathematical and provenance review.
