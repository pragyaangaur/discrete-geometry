# A 52-row covering array with four nonuniform columns

FG007 independently verifies the explicit unbalanced array printed in Contribution 41 of the 23 December 2026 supplement. The source reports that 52 is the known optimum and that precisely eight equivalence classes are possible. This manuscript's principal claim is existence of the concrete strength-five 52-row array with exactly four nonuniform columns. It does not certify the published optimum or the exhaustive classification.

Lean declaration `FiniteGeometry.CoveringArrays.exists_array` states existence of a set of 52 distinct rows, strength five on eight columns, and exactly four nonuniform columns. Its projection model represents a binary row by its support and uses all subsets of the selected columns as desired patterns. It also proves the concrete witness cardinality, strength and nonuniform-column count independently.

Run `bash scripts/check_finite_geometry.sh` from repository root and `python3 finite-geometry/manuscripts/covering-array-nonuniform/verify.py`. Research manuscript pending review; witness credited to the supplement.
