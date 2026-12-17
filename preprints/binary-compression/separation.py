"""Six-step separation from signed and permuted binary sums."""

from itertools import combinations, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions.")

I = range(6)
target = (2, 3, 5)
missing = {(0, 3, 4), (1, 3, 4), target}


def accepted(order, signs):
    # Groups list the labels at a node in traversal order. A split is
    # admissible only if its saturated triples all demand the same sign.
    def visit(group):
        if len(group) < 3:
            return True, False
        good = bad = False
        for j in range(1, len(group)):
            left, right = group[:j], group[j:]
            need = [set(), set()]
            free = None
            for p in combinations(group, 3):
                if p[0] in right or p[-1] in left:
                    continue
                slot = int(p[1] in right)
                t = tuple(sorted(p))
                s = prod(signs[i] for i in p) * (-1) ** sum(
                    a > b for a, b in combinations(p, 2)
                )
                if t == target:
                    free = (slot, s)
                if t not in missing:
                    need[slot].add(-s if t == (2, 3, 4) else s)
            if len(need[0] | need[1]) > 1:
                continue
            x, a = visit(left)
            if not x:
                continue
            y, b = visit(right)
            if not y:
                continue
            good = True
            if free is None:
                bad |= a or b
            else:
                k, s = free
                bad |= need[k] != {s}
        return good, bad

    return visit(order)


total = 0
for order in permutations(I):
    if order[0] > order[-1]:
        continue
    for signs in product((-1, 1), repeat=5):
        good, bad = accepted(order, (1, *signs))
        assert not bad
        total += good
assert total == 96
print("All 96 compatible signed orders force the missing coefficient to +1.")
