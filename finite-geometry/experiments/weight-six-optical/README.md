# Weight-six optical orthogonal code searches

Related to Contribution 32. Baicheva and Topalova, [Axioms 15 (2026), 35](https://doi.org/10.3390/axioms15010035), Section 3.1, report not finding optimal weight-six codes at lengths 122, 123, 124, 126. We used the published length-125 and length-127 Table A2 constructions as search seeds.

`search_weight6.cpp` counts repeated unsigned directed-difference-pair residues and invalid zero/antipodal distances. For each of lengths 122, 123, 124 and 126, 20 annealing restarts of one million steps were completed with seed 20261231. Best nonzero costs were 2, 2, 1, 2 respectively. `search_weight6_repair.cpp` supplements this with exact restricted replacement of two blocks, enumerating admissible difference masks of normalized six-subsets. A further 15-restart run at length 124 did not yield a zero-cost witness; best cost 1.

Compile using a C++17 compiler, then invoke the executable with length, restart count, step count and seed, e.g. `./search_weight6 124 20 1000000 20261231`. These failures establish no nonexistence result; all four search targets remain unverified in our programme. Weight-six code existence at these parameters should be cross-checked against later literature before prioritizing further search.
