"""Verify the five-variable expansion and both symmetric allocations exactly."""
from collections import Counter
from itertools import combinations, permutations


def elementary(j):
    return Counter(tuple(int(i in s) for i in range(5))
                   for s in combinations(range(5), j))


def product(*factors):
    out = Counter({(0,)*5: 1})
    for f in factors:
        prev, out = out, Counter()
        for a, x in prev.items():
            for b, y in f.items():
                out[tuple(i+j for i, j in zip(a, b))] += x*y
    return out


def check():
    t, b, c, d, e = map(elementary, range(1, 6))
    p = Counter()
    for k, factors in [(1, [t,b,c]), (-1, [t,t,d]), (-1, [c,c]), (1, [t,e]),
                       (-2, [t,b,e]), (2, [c,e]), (1, [e,t,d]), (-1, [e,e])]:
        for a, v in product(*factors).items():
            p[a] += k*v
    expected = Counter()
    for k, pattern in [(1,'32100'), (2,'31110'), (4,'22110'), (8,'21111'),
                       (2,'22200'), (-2,'32111'), (-4,'22211'),
                       (1,'32221'), (4,'22222')]:
        for a in set(permutations(map(int, pattern))):
            expected[a] = k
    assert p == expected
    # Multiply by 5! and subtract the sums of permuted squares.
    residual = Counter({a: 120*k for a,k in p.items()})
    for perm in permutations(range(5)):
        for k, pattern in [(40,'32001'), (-40,'32111'), (10,'32221'),
                           (40,'12201'), (-40,'22211'), (10,'32221')]:
            residual[tuple(int(pattern[i]) for i in perm)] -= k
    assert min(residual.values()) >= 0 and max(residual.values()) > 0


if __name__ == '__main__':
    check()
    print('Polynomial checks passed.')
