"""Maximum-volume polycubes up to all lattice symmetries, without listing trees or shapes.

Burnside over signed permutations of the axes.  Fix(g) is found by peeling "sink"
colours (contiguous paths) while tracking the induced automorphism phi of the tree.
Assumes paper 008's criterion.  Usage: python formula_free.py DIMENSION MAX_N
"""
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial

# A mark is a phi-orbit of special vertices: (orbit length, E, P, Z).  Entry J of a tuple is
# the weight for a phi-orbit of J (path, vertex) incidences: the path ends there (E),
# passes through (P), or passes through and is reversed about it (Z).


def subsets(t):
    for k in range(len(t) + 1):
        for c in combinations(range(len(t)), k):
            yield tuple(t[i] for i in c), tuple(t[i] for i in range(len(t)) if i not in c)


def orbit_kinds(c, sign, m, k):
    """Vertex orbits of a cycle of c paths glued k at a time: lists of (length, type, J, count)."""
    L = c // k
    if sign > 0:
        if k == 1:
            yield 1, [(c, "E", c, 2), (c, "P", c, m - 1)]
        else:                                   # shared vertex: an end or an interior vertex
            yield 2, [(L, "E", c, 1), (c, "E", c, 1), (c, "P", c, m - 1)]
            yield m - 1, [(L, "P", c, 1), (c, "E", c, 2), (c, "P", c, m - 2)]
    else:
        rest = [(2 * c, "E", 2 * c, 1), (2 * c, "P", 2 * c, (m - 1) // 2)]
        if m % 2 == 0:
            yield 1, [(L, "Z", c, 1)] + rest
        elif k == 1:
            yield 1, rest


def placements(marks, kinds):
    """Put mark orbits on distinct vertex orbits; yield (weight, [(mark or None, length, count)])."""
    if not marks:
        yield 1, [(None, l, n) for l, _, _, n in kinds]
        return
    mark, l = marks[0], marks[0][0]
    for i, (length, kind, J, n) in enumerate(kinds):
        if length == l and n > 0:
            w = n * l * mark["EPZ".index(kind) + 1][J]
            if w:
                left = kinds[:i] + [(length, kind, J, n - 1)] + kinds[i + 1:]
                for w2, out in placements(marks[1:], left):
                    yield w * w2, out + [(mark, l, 1)]


@lru_cache(None)
def fix(contiguous, general, marks, top):
    """Invariant structures; contiguous/general are tuples of colour cycles (length, sign, m)."""
    if contiguous:
        (c, sign, m), total = contiguous[0], 0
        for k in (k for k in range(1, c + 1) if c % k == 0):
            L = c // k
            for on, off in subsets(marks):
                for ways, kinds in orbit_kinds(c, sign, m, k):
                    if not ways:
                        continue
                    for w, orbits in placements(on, kinds):
                        new = [L]
                        for t in (1, 2, 3):
                            new.append(tuple(
                                sum(n * (l // L) * (mk[t][J] if mk else 1)
                                    for mk, l, n in orbits if J % l == 0)
                                if J and J % L == 0 else 0 for J in range(top + 1)))
                        total += ways * w * fix(contiguous[1:], general,
                                                tuple(sorted(off + (tuple(new),))), top)
        return total
    if not general:
        return int(not marks or (len(marks) == 1 and marks[0][0] == 1))
    marks = tuple(sorted((l, e, tuple(x * x for x in e),
                          tuple(e[2 * J] if 2 * J <= top else 0 for J in range(top + 1)))
                         for l, e, _, _ in marks))
    return sum((-1) ** (len(s) + 1) * fix(s, rest, marks, top)
               for s, rest in subsets(general) if s)


def partitions(n, top=None):
    if n == 0:
        yield ()
    for k in range(min(n, top or n), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r


def cycle_types(size, m):
    """(number of signed permutations of these axes, their cycles)."""
    for lam in partitions(size):
        z = 1
        for c in set(lam):
            z *= c ** lam.count(c) * factorial(lam.count(c))
        for signs in product((1, -1), repeat=len(lam)):
            yield (Fraction(factorial(size), z) * 2 ** (size - len(lam)),
                   tuple((c, s, m) for c, s in zip(lam, signs)))


def free_general(groups):
    """groups: list of (number of axes, edges per axis), distinct edge counts, all >= 1."""
    total, order = 0, 1
    for size, _ in groups:
        order *= 2 ** size * factorial(size)
    top = 2 * max(size for size, _ in groups) if groups else 1
    for combo in product(*(list(cycle_types(s, m)) for s, m in groups)):
        w, cycles = 1, ()
        for a, b in combo:
            w *= a
            cycles += b
        total += w * fix((), tuple(sorted(cycles)), (), top)
    value = Fraction(total) / order
    assert value.denominator == 1, value
    return int(value)


def free(d, n):
    q, r = divmod(n - 1, d)
    return free_general([(s, m) for s, m in ((d - r, q), (r, q + 1)) if s and m])


if __name__ == "__main__":
    d, max_n = int(sys.argv[1]), int(sys.argv[2])
    print(f"d={d}:", ", ".join(str(free(d, n)) for n in range(1, max_n + 1)))
