# FG030 — binary asymmetric covering codes and profiles

General rank and puncturing inequalities for literal binary support covers, exact small values at lengths 3–6, unconditional profile lower bounds 13, 20, 33 at lengths 7–9, and explicit verified upper bounds 14, 23, 40. Assuming D(7,2) ≥ 14, the profile lower bounds at lengths 8–9 strengthen to 22 and 35. Assuming additionally D(8,2) ≥ 23 gives the conditional 36 lower bound at length 9. These hypotheses remain explicit in the principal Lean theorems. Independent exact profile enumeration and literal witness checks in `verify.py`; no optimality claim for lengths 7–9 and no published-bound improvement claim.

The 40-word length-nine witness was found by `search.cpp` with arguments `9 40 100 30000 58492` (length, target size, restarts, steps, seed). The independent verifier requires no search.
