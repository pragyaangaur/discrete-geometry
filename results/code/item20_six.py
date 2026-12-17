"""Exact checks for the six-edge spatial inequality. Python 3, standard library."""
from itertools import combinations

V = range(6)
T = list(combinations(V, 3))
# Each pair consists of the endpoint removed in space followed by planar removals.
plans = [
    [(0, '123'), (1, '23'), (2, '3')],
    [(5, '432'), (4, '32'), (3, '2')],
    [(0, '541'), (1, '52'), (2, '5')],
    [(0, '125'), (1, '25'), (5, '4')],
    [(0, '543'), (1, '23'), (2, '5')],
]


def lines(plan):
    space = list(V)
    out = []
    for k, word in plan:
        assert k in (space[0], space[-1])
        space.remove(k)
        plane = space.copy()
        assert len(word) == len(plane) - 2
        for j in map(int, word):
            assert j in (plane[0], plane[-1])
            plane.remove(j)
            out.append(tuple(T.index(tuple(sorted((i, j, k)))) for i in plane))
    assert len(set(sum(out, ()))) == 16
    return out


def survivors():
    xs = range(1 << 19)
    for plan in plans:
        masks = [sum(1 << i for i in t) for t in lines(plan)]
        xs = [x for x in xs if sum(0 < (x & m) < m for m in masks) <= 1]
        print('remaining', len(xs))
    return xs


def gram(x, omit):
    def coeff(i, k, l):
        if i in (k, l):
            return 0
        b = T.index(tuple(sorted((i, k, l))))
        if b == omit:
            return 0
        return (-1) ** (((x >> b) & 1) + (i > k) + (i > l))
    a = [[coeff(i, k, l) for k, l in combinations(V, 2)] for i in V]
    return [[sum(u*v for u, v in zip(r, s)) for r in a] for s in a]


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def choices(x):
    for plan in plans:
        for t in lines(plan):
            for i, j in combinations(t, 2):
                if ((x >> i) ^ (x >> j)) & 1:
                    return (i, j)
    assert x == 0
    return (None,)


if __name__ == '__main__':
    xs = survivors()
    assert xs == sorted([0, 3, 262143, 524287] + [1 << i for i in range(19)])
    assert gram(0, None)[0] == [10, 6, 0, -2, 0, 6]
    for x in xs[1:]:
        witnesses = []
        for i in choices(x):
            g = gram(x, i)
            for label, z in [('A', [0, 1, 2, 4]), ('B', [0, 2, 3, 5])]:
                if all(det([[107*(a == b)-6*g[a][b] for b in z[:t]]
                            for a in z[:t]]) > 0 for t in range(1, 5)):
                    witnesses.append(label)
                    break
            else:
                raise AssertionError((x, i))
        print(x, *choices(x), ''.join(witnesses))
