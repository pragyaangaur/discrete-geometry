"""Eliminate the sixth variable first, using tuple-indexed alternating arrays."""

from certificate import V as y, lam as x, ctx, determinant, expand, word
from itertools import combinations
from math import prod, comb

R = range(6)
D = range(5)
s = sum(y)


def sym(k):
    return sum(map(prod, combinations(y, k)))


h = s * x**2 - sym(3) * x + sym(5)
z = x**3 - sym(2) * x**2 + sym(4) * x - sym(6)
q = x * h - s * z
form = dict(zip(combinations(range(8), 3), [1 - int(c) for c in word], strict=True))


def link(i, t):
    a = (i,) + t
    if len(set(a)) != len(a):
        return 0
    b = tuple(k + 2 for k in sorted(a))
    return (-1) ** sum(l > r for l, r in combinations(a, 2)) * form[
        (0,) + b if len(a) == 2 else b
    ]


def delta(i, t):
    return link(i, t) - link(5, t)


def g(i, j, n):
    return sum(
        prod(y[k] for k in t) * delta(i, t) * delta(j, t) for t in combinations(R, n)
    )


u = [sum(y[k] * delta(i, (k,)) for k in R) for i in D]


def det(M):
    # Laplace expansion along the last row with shared minors
    from functools import lru_cache

    @lru_cache(None)
    def minor(cols):
        if not cols:
            return x**0
        return sum(
            (-1) ** (len(cols) - 1 + i)
            * M[len(cols) - 1][k]
            * minor(cols[:i] + cols[i + 1 :])
            for i, k in enumerate(cols)
        )

    return minor(tuple(R))


for t in (None, sum(y[3:])):
    a, b = (1, 0) if t is None else (t, 1)
    L = (a + b * s) * x
    M = [
        [int(i == j) * L - y[i] * (a * g(i, j, 1) + b * g(i, j, 2)) for j in D]
        + [y[i] * u[i]]
        for i in D
    ]
    M.append([(a * z + b * x * h) * v for v in u] + [q])
    P = y[5] * det(M)
    for j in D:
        N = [row[:] for row in M]
        for i in D:
            N[i][j] = L * y[i]
        N[5][j] = 0
        P += det(N)
    assert P == determinant(t)
    powers = [(x**0, 0 * x), (0 * x, x**0)]
    for i in range(2, 8):
        powers.append(
            tuple(sym(3) * p - s * sym(5) * r for p, r in zip(powers[-1], powers[-2]))
        )
    C = [
        ctx.from_dict({k[:6] + (0, 0): v for k, v in P.terms() if k[6] == i})
        * s ** (7 - i)
        for i in range(8)
    ]
    for j, _, target in expand(P):
        B, A = [
            sum(comb(i, j) * C[i] * powers[i - j][l] for i in range(j, 8))
            for l in range(2)
        ]
        plus = ctx.from_dict({k: max(0, v) for k, v in A.terms()})
        assert 9 * sym(3) * (B + sym(3) * A) - 10 * s * sym(5) * plus == target
    print("Confirmed", t, len(P), flush=True)
