# A fully checked resolving set of 43 binary projective lines

FG008 independently verifies the 43-line resolving set from Contribution 16, printed pp. 107–108 of the supplement. Lines are canonical triples `(a,b,a XOR b)` of distinct nonzero vectors, sorted increasingly. Their graph distance is 0 for identical lines, 1 for intersecting lines and 2 for disjoint lines. This is the graph on the lines of PG(6,2).

Principal Lean declaration `FiniteGeometry.GrassmannResolving.exists_resolving_43` asserts existence of a 43-line list of distinct valid lines distinguishing every pair of valid binary projective lines. Supporting theorems verify the complete 2667-line universe, membership, and each block of a sorted signature certificate; all signature data are checked in Lean against the actual distances. The source's lower bound 40 is outside this Lean proof's scope.

`witness.txt` contains the source's lines normalized as triples. `generate_certificate.py` reproduces the sorted line/signature data chunks. `verify.py` independently checks the 2667 graph vertices and distinct signatures. Run `bash scripts/check_finite_geometry.sh` from the repository root and `python3 finite-geometry/manuscripts/grassmann-resolving/verify.py`. Research manuscript pending review, crediting the source construction.
