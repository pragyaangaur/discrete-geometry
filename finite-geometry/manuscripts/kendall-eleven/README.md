# FG032 — seven-symbol Kendall distance eleven

Independent normalized exhaustive computations obtain P(7,11)=8, improving the supplement's interval 8–10. The 8-word witness, normalization and general coloring / branch bounds are standard-axiom Lean verified. The global exhaustive upper bound is independently reproduced by two solver-free C++ implementations and is computational rather than kernel replay. Independent mathematical and literature-priority review pending.

Reproduce the witness with `python3 verify.py`. Run `c++ -O3 -std=c++17 search.cpp -o search && ./search 11 10` for the discovery exclusion, and `c++ -O3 -std=c++17 verify.cpp -o verify && ./verify` for the separate exact check. Both searches normalize one word to the identity; the first uses 21-bit pair masks, the second literal position comparisons and different vertex ordering. The independent upper bound reports 2520 candidates, 4,441,486 recursive calls, and false for an eight-clique.
