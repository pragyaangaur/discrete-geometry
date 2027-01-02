"""Check the explicit d = 3 formulas and recompute the constants L_d of the paper.

Usage: python3 -B check_growth.py
"""
from math import comb
from formula_fixed import F
from formula_free import free

# n mod 6 -> (coefficients of n^6, ..., n^0, denominator)
D3 = {0: ((8, -45, 72, 9, -54, 648, 0), 3888),
      1: ((8, -45, 105, 257, 63, 3396, 7880), 11664),
      2: ((8, -45, 72, 133, 342, 360, 512), 3888),
      3: ((8, -45, 60, 117, -135, 648, 243), 3888),
      4: ((8, -45, 69, 293, -558, 1272, 4064), 11664),
      5: ((8, -45, 60, 49, 405, -444, -913), 3888)}


def explicit(n):
    coefficients, denominator = D3[n % 6]
    value = 0
    for c in coefficients:
        value = value * n + c
    return value, denominator


bad = 0
for n in range(4, 301):
    value, denominator = explicit(n)
    bad += value != denominator * free(3, n)
print("explicit d=3 formulas against formula_free.py, 4 <= n <= 300:", bad, "mismatches")

fail = bad
for d, expected in ((2, 2), (3, 24), (4, 752), (5, 45120)):
    k = 3 * d - 3
    values = [F((q,) * d) for q in range(1, k + 3)]
    # k-th finite differences of a degree-k polynomial are constant: k! times its leading term
    diffs = [sum((-1) ** (k - i) * comb(k, i) * values[s + i] for i in range(k + 1)) for s in (0, 1)]
    factorial = 1
    for i in range(2, k + 1):
        factorial *= i
    ok = diffs[0] == diffs[1] == expected * factorial
    fail += not ok
    print(f"L_{d} = {diffs[0] / factorial:g}", "ok" if ok else "MISMATCH")
raise SystemExit(bool(fail))
