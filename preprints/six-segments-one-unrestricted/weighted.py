"""Six-segment weighted inertia checks. Python 3, standard library."""

from itertools import combinations, product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
E = range(6)
T = list(combinations(E, 3))


def val(S, i, j, k):
    if i == j or i == k or j == k:
        return 0
    return S[T.index(tuple(sorted((i, j, k))))] * (-1) ** ((i > j) + (i > k) + (j > k))


def valid(S):
    for i in E:
        f = lambda j, k: val(S, i, j, k)
        for a, b, c, d in combinations([j for j in E if j != i], 4):
            if f(a, b) * f(c, d) == -f(a, c) * f(b, d) == f(a, d) * f(b, c):
                return False
    return True


def matrices(S):
    pairs = list(combinations(E, 2))
    A = [[val(S, i, j, k) for j, k in pairs] for i in E]

    def gram(p):
        return tuple(
            tuple(sum(u * v for u, v in zip(x[p], y[p])) for y in A) for x in A
        )

    return gram(slice(5, None)), gram(slice(5))


# Coefficients of det(X I + B) by Newton identities
def char(B):
    C = B
    t = []
    p = [1]
    for j in range(1, 7):
        t.append(sum(C[i][i] for i in E))
        q = sum((-1) ** i * p[-i - 1] * x for i, x in enumerate(t))
        assert q % j == 0
        p.append(q // j)
        if j < 6:
            C = [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in C]
    return tuple(p)


def sample(A, B, z):
    a, b, h = 1 - 4 * z - z * z, 1 + 4 * z - z * z, 18 - 2 * z * z
    return char(
        [
            [
                (h if i == j else 0)
                - (b if i == 0 and j else a) * A[i][j]
                - b * B[i][j]
                for j in E
            ]
            for i in E
        ]
    )


def interpolate(v):
    # scaled by 12!
    p = [0] * 13
    q = [1]
    for i in range(13):
        for j, x in enumerate(q):
            p[j] += x * v[0] * (factorial(12) // factorial(i))
        v = [b - a for a, b in zip(v, v[1:])]
        q = [x - i * y for x, y in zip([0] + q, q + [0])]
    return p


def sign(a, b):
    if a < 0:
        return -sign(-a, -b)
    if b >= 0:
        return int(a + b > 0)
    return 1 if a * a > 5 * b * b else -1


def transform(p):
    # (1+x)^12 p((sqrt(5)-2)x/(1+x))
    a, b = 1, 0
    v = [[0, 0] for _ in range(13)]
    for i, c in enumerate(p):
        for j in range(i, 13):
            x = c * comb(12 - i, j - i)
            v[j][0] += a * x
            v[j][1] += b * x
        a, b = -2 * a + 5 * b, a - 2 * b
    return v


def variation(seq):
    nz = [s > 0 for s in seq if s]
    return sum(a != b for a, b in zip(nz, nz[1:]))


def direct(P):
    V = {1: 0}
    for row in P[1:]:
        S = {sign(a, b) for a, b in row} - {0}
        if not S:
            continue
        V = {s: max(w + (t != s) for t, w in V.items()) for s in S}
    return max(V.values()) <= 2


def half(P, reverse):
    # replace x by x/(1+x) clearing degree 12 or replace it by 1+x
    Q = []
    for row in P:
        if reverse:
            row = row[::-1]
        out = [[0, 0] for _ in range(13)]
        for i, (a, b) in enumerate(row):
            for j in range(i, 13):
                c = comb(12 - i, j - i)
                out[j][0] += a * c
                out[j][1] += b * c
        Q.append(out[::-1] if reverse else out)
    return Q


def verify(P, d=0):
    if direct(P):
        return d
    assert d < 20
    return max(verify(half(P, False), d + 1), verify(half(P, True), d + 1))


seen = set()
depths = []


def check(S, h):
    A, B = matrices(S)
    u = sample(A, B, 0)
    if h == 1 and variation(u) > 2:
        return
    key = tuple(sample(A, B, z) for z in range(13))
    if key in seen:
        return
    seen.add(key)
    coeffs = [interpolate(v) for v in zip(*key)]
    # An additional interpolation check outside the thirteen sample points.
    assert [sum((-1) ** i * c for i, c in enumerate(row)) for row in coeffs] == [
        factorial(12) * v for v in sample(A, B, -1)
    ]
    P = [transform(row) for row in coeffs]
    assert variation(u) <= 2
    depths.append(verify(P))


def dual(S):
    return tuple((-1) ** sum(t) * S[T.index(tuple(sorted(set(E) - set(t))))] for t in T)


# The five removal schemes from item20_six.py. Only their surviving
# masks need be checked here. The script below verifies the masks too.
plans = [
    [(0, "123"), (1, "23"), (2, "3")],
    [(5, "432"), (4, "32"), (3, "2")],
    [(0, "541"), (1, "52"), (2, "5")],
    [(0, "125"), (1, "25"), (5, "4")],
    [(0, "543"), (1, "23"), (2, "5")],
]


def groups(plan):
    r = list(E)
    for i, w in plan:
        assert i in (r[0], r[-1])
        r.remove(i)
        v = r.copy()
        for j in map(int, w):
            assert j in (v[0], v[-1])
            v.remove(j)
            yield [T.index(tuple(sorted((i, j, k)))) for k in v]


def survivors():
    masks = range(1 << 19)
    for plan in plans:
        lines = [sum(1 << j for j in g) for g in groups(plan)]
        masks = [x for x in masks if sum(0 < (x & m) < m for m in lines) < 2]
    assert len(masks) == 23
    for x in masks:
        if not x:
            continue
        S = tuple((-1) ** ((x >> i) & 1) for i in range(20))
        pair = next(
            (i, j)
            for plan in plans
            for g in groups(plan)
            for i, j in combinations(g, 2)
            if S[i] != S[j]
        )
        for i in pair:
            F = S[:i] + (0,) + S[i + 1 :]
            for U in [F, dual(F)]:
                assert variation(sample(*matrices(U), 0)) <= 2
    print("Removal survivors including the positive mask:", len(masks))


if __name__ == "__main__":
    survivors()
    count = 0
    for rest in product([1, -1], repeat=10):
        S = (1,) * 10 + rest
        if valid(S):
            count += 1
            for i in range(20):
                check(S[:i] + (0,) + S[i + 1 :], 1)
            for i, j in combinations(range(10, 20), 2):
                check(tuple(0 if l in (i, j) else x for l, x in enumerate(S)), 2)
    assert count == 62 and len(seen) == 164 and max(depths) == 13
    print("Normalized patterns:", count, "distinct polynomial tests:", len(seen))
    print("Maximum subdivision depth:", max(depths))
