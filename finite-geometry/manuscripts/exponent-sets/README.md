# Exact spans of small exponent sets

FG009 verifies the finite normalized exponent problem in Contribution 19, printed p. 112. For each size 3–7 the principal declaration `FiniteGeometry.ExponentSets.minimum_<k>` proves both existence and exclusion of every smaller bound. The general search-completeness theorem is independent of the parameters. The orbit-code implication is outside the manuscript's scope.

The included C++ search reproduces the known optimal 2-Golomb ruler spans through 12 (OEIS A392461). Its log includes exact unsuccessful search sizes and one witness for each size. Run `c++ -O3 exponent_sets.cpp -o /tmp/exponent-sets && /tmp/exponent-sets 3 12`. The Python implementation reproduces the smaller rows, e.g. `python3 exponent_sets.py 10`. Values for sizes 8–12 are computational and literature-confirmed, with the Lean proof currently covering sizes 3–7. The source results and published sequence retain attribution. No novelty claim.
