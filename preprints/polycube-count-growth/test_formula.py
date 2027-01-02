"""Compare the recursions with counts obtained in other ways.  Runs in under a minute.

Exits with status 1 if anything disagrees.
"""
from fractions import Fraction
from count_by_trees import trees
from count_fixed import aut, colourings, partitions
from formula_fixed import F, balanced
from formula_free import free

bad = cases = 0
for n, level in trees(8):
    for m in partitions(n - 1):
        cases += 1
        bad += F(m) != 2 ** len(m) * sum(Fraction(colourings(a, m), aut(a)) for a in level)
print(f"fixed counts, every edge distribution, n <= 8: {cases} cases, {bad} mismatches")


def kurz(n):
    a, b = [(4, 0), (13, 20), (4, 8), (5, 8)][n % 4]
    return Fraction(n ** 3 - 2 * n * n + a * n + b, 32 if n % 2 else 16)


wrong = sum(free(2, n) != kurz(n) for n in range(1, 201))
bad += wrong
print("d=2 against Kurz's 2008 theorem, n <= 200:", wrong, "mismatches")
# Stored counts.  d = 3, n <= 12 and d = 4, n <= 10: exhaustive listing of polycubes, see
# ../perfect-polycubes/independent-counts.  The last value of d = 3 and d = 4, and d = 5 for
# n >= 7: count_by_trees_parallel.py.  Smaller d = 5 values: one class per tree.
for d, known in ((3, [1, 1, 1, 2, 9, 31, 48, 260, 532, 381, 2035, 3652, 2189]),
                 (4, [1, 1, 1, 2, 3, 27, 165, 561, 854, 8240, 30542]),
                 (5, [1, 1, 1, 2, 3, 6, 79, 766, 4547])):
    got = [free(d, n) for n in range(1, len(known) + 1)]
    wrong = sum(x != y for x, y in zip(got, known))
    bad += wrong
    print(f"d={d}, n <= {len(known)}:", wrong, "mismatches")
raise SystemExit(bool(bad))
