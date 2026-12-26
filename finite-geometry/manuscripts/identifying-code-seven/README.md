# Improved identifying codes for six- and seven-symbol Hamming graphs

FG006 improves the unresolved alphabet-seven upper bound reported in Contribution 42 of the 23 December 2026 supplement. We found an initial 48-word code and subsequently a stronger 47-word code with independently checked identifiers. We also independently improved the six-symbol code from 35 to 34 words. The exact minima remain unresolved. The lower bound 39 in the source agrees with the published general result of [Junnila, Laihonen and Lehtilä](https://doi.org/10.37236/7828). The subsequent [Shinde–Mane paper](https://doi.org/10.1007/s10623-026-01932-9) concerns restricted group and linear codes. A preliminary public literature search found no further result for the seven-symbol unrestricted case; comprehensive priority review remains open.

Principal Lean declarations are `FiniteGeometry.IdentifyingCodes.exists_identifying_seven`, `counterexample_seven`, `exists_identifying_seven47`, and `exists_identifying_six34`. The same actual Hamming-graph model used to verify the supplied alphabet-five and alphabet-six witnesses proves the cardinality, coverage and uniqueness of all identifiers for all new codes.

- `witness.txt` lists the 48 words; `witness47.txt` lists the stronger 47-word witness; `witness6_34.txt` lists the 34-word witness for six symbols.
- `verify.py` independently checks all 343 vertices for each seven-symbol witness and all 216 vertices for the six-symbol witness.
- `search.cpp` gives the initial seeded search. Compile using `clang++ -O3 -std=c++17 search.cpp -o search`. Invocation `./search 30 1000000 20261224` found the zero-cost size-48 witness in restart 0 at step 990667 in our environment.
- `search47.cpp` starts with a 47-word subset, gives targeted proposals to repair collisions and empty identifiers, and uses the 48-word witness as a fixed seed. Compile similarly. Invocation `./search47 25 1000000 20261225` found the size-47 witness in restart 1 at step 677890.

- `search6_34.cpp` starts with a 34-word subset of the source's size-35 code. Invocation `./search6_34 25 1000000 20261228` found the size-34 witness in restart 0 at step 595546.

Run `bash scripts/check_finite_geometry.sh` from repository root and `python3 finite-geometry/manuscripts/identifying-code-seven/verify.py`. Research manuscript pending independent literature and mathematical review.
