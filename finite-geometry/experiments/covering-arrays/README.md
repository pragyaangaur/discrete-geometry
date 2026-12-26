# Complement-closed 52-row strength-five array search

The source reports seven balanced classes of 52-row optimal arrays. We tried constructing a balanced array with the additional condition of being a union of complemented pairs of rows. A pair contributes equally to every column weight. The 128-orbit exact model requires 26 orbits and 896 projection-pattern clauses, with inclusion of the zero-row orbit permitted by column flips. `python3 covering_balanced_search.py 90000 /tmp/array.txt` returned unknown after a 90-second Z3 timeout.

`search_covering_balanced.cpp` is a separate seeded annealing search over 26 orbits, using the number of uncovered pattern orbits as cost. Compiled with a C++17 compiler, it completed 100 restarts, one million steps each, with best nonzero cost 12. No witness was found. These bounded runs give no nonexistence proof and do not rule out balanced arrays, whether complement-closed or otherwise.
