"""Fixed (translation-only) counts F(m_1..m_d) by a sink-peeling recursion; no tree enumeration.

A mark is (e, f): the weight its vertex picks up from each path that ends there (e)
or passes through it (f).  All steps are polynomial in the m_i.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import comb


def subsets(t):
    t = tuple(t)
    for k in range(len(t) + 1):
        for c in combinations(range(len(t)), k):
            yield tuple(t[i] for i in c), tuple(t[i] for i in range(len(t)) if i not in c)


def set_partitions(s):
    if not s:
        yield []
        return
    for with_first, rest in subsets(s[1:]):
        for p in set_partitions(rest):
            yield [(s[0],) + with_first] + p


def place(n, marks):
    """Weighted ways to put the marks on distinct vertices of a path with n >= 2 vertices."""
    def falling(x, k):
        r = 1
        for i in range(k):
            r *= x - i
        return r
    total = 0
    for ends, inner in subsets(marks):
        if len(ends) <= 2:
            w = falling(2, len(ends)) * falling(n - 2, len(inner))
            for e, _ in ends:
                w *= e
            for _, f in inner:
                w *= f
            total += w
    return total


@lru_cache(None)
def cactus(ms, marks):
    """Trees glued from contiguous paths with ms edges, marks on distinct vertices."""
    if not ms:
        return int(len(marks) <= 1)
    n, total = ms[0] + 1, 0
    for on, off in subsets(marks):
        w = place(n, on)
        if w:
            new = (n - len(on) + sum(e for e, _ in on), n - len(on) + sum(f for _, f in on))
            total += w * cactus(ms[1:], tuple(sorted(off + (new,))))
    return total


def distribute(marks, k):
    if not marks:
        yield [()] * k
        return
    for rest in distribute(marks[1:], k):
        for i in range(k):
            yield rest[:i] + [(marks[0],) + rest[i]] + rest[i + 1:]


@lru_cache(None)
def structures(ms, marks=()):
    """All criterion structures with these edge counts; marks N weigh a vertex by N^degree."""
    if not ms:
        return int(len(marks) <= 1)
    total = 0
    for s, rest in subsets(ms):
        if not s:
            continue
        for blocks in set_partitions(s):
            for split in distribute(marks, len(blocks) + 1):
                w, new = (-1) ** (len(s) + 1), []
                for b, y in zip(blocks, split):
                    w *= cactus(tuple(sorted(b)), tuple(sorted((x, x * x) for x in y)))
                    new.append(1 + sum(b) - len(y) + sum(y))
                if w:
                    total += w * structures(rest, tuple(sorted(split[-1] + tuple(new))))
    return total


def F(ms):
    return structures(tuple(sorted(ms)))


def balanced(d, n):
    q, r = divmod(n - 1, d)
    return comb(d, r) * F((q,) * (d - r) + (q + 1,) * r)
