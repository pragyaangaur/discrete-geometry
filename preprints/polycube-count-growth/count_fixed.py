"""Fixed (translation-only) counts for ANY edge counts m_1..m_d, balanced or not.

F(m) = 2^d * sum over trees of (criterion colourings with m_i edges of colour i) / |Aut|.
Dividing by |Aut| is exact because a translation fixing a finite polycube is trivial.
Assumes paper 008's criterion: each colour on a path, containment digraph acyclic.
Usage: python count_fixed.py MAX_N
"""
import sys
from fractions import Fraction
from math import factorial
from count_by_trees import trees


def aut(adj):
    """Automorphisms of a tree, by brute-force rooted matching."""
    def code(v, p):
        kids = sorted(code(w, v) for w in adj[v] if w != p)
        size = 1
        for k in kids:
            size *= k[1]
        names = [k[0] for k in kids]
        for x in set(names):
            size *= factorial(names.count(x))
        return "(" + "".join(names) + ")", size
    codes = [code(v, -1) for v in range(len(adj))]
    return codes[0][1] * sum(c[0] == codes[0][0] for c in codes)


def colourings(adj, m):
    n, d = len(adj), len(m)
    edges = [(v, w) for v in range(n) for w in adj[v] if v < w]
    index = {e: i for i, e in enumerate(edges)}
    paths = set()

    def walk(v, p, mask):
        if mask:
            paths.add(mask)
        for w in adj[v]:
            if w != p:
                walk(w, v, mask | 1 << index[min(v, w), max(v, w)])
    for v in range(n):
        walk(v, -1, 0)
    by_size = sorted(paths, key=lambda p: p.bit_count())
    options = {}                    # k -> [(edge set of size k on a path, its span)]
    for k in set(m):
        found = {}
        for p in by_size:
            bits = [1 << i for i in range(n - 1) if p >> i & 1]
            def pick(i, left, mask):
                if left == 0:
                    found.setdefault(mask, p)
                elif len(bits) - i >= left:
                    pick(i + 1, left - 1, mask | bits[i])
                    pick(i + 1, left, mask)
            pick(0, k, 0)
        options[k] = list(found.items())

    def acyclic(ch):
        left = list(ch)
        while left:
            for x in left:
                if not any(x[1] & y[0] for y in left if y is not x):
                    left.remove(x)
                    break
            else:
                return False
        return True

    def go(i, used, ch):
        if i == d:
            return acyclic(ch)
        return sum(go(i + 1, used | b, ch + [(b, s)])
                   for b, s in options[m[i]] if not b & used)
    return go(0, 0, [])


def partitions(n, top=None):
    if n == 0:
        yield ()
    for k in range(min(n, top or n), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r


if __name__ == "__main__":
    for n, level in trees(int(sys.argv[1])):
        for m in partitions(n - 1):
            f = 2 ** len(m) * sum(Fraction(colourings(a, m), aut(a)) for a in level)
            print(len(m), n, m, f, flush=True)
