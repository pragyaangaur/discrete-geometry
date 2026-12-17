"""Exact six-axis coefficient certificate. Run beside the earlier preprints."""

from pathlib import Path
from itertools import combinations
from math import prod, comb
import sys

here = Path(__file__).resolve().parent
base = here.parent / "eight-step-disks"
sys.path.insert(0, str(base))
from verify import blade, strip, triples, ctx, w

if not __debug__:
    raise RuntimeError("Enable assertions")
word = (here / "cases.txt").read_text().strip()
F = {blade(t): 1 - int(c) for t, c in zip(triples, word, strict=True) if c != "1"}
assert all(F[blade((0, 1, j))] == 1 for j in range(2, 8))
assert strip(strip(F, 2), 3).keys() == {1, 2, 16}
assert all(
    strip(F, 2).get(k, 0) == strip(F, 3).get(k, 0)
    for k in set(strip(F, 2)) | set(strip(F, 3))
    if not k & 12
)
R = range(6)
K = {blade(t): int(t != (2, 3)) for t in combinations(R, 2)}
assert all(F.get(4 * k + (1 << j), 0) == v for k, v in K.items() for j in (0, 1))
T = {k // 4: v for k, v in F.items() if not k & 3}
V = w[:6]
lam = w[6]
m = sum(V)


def elem6(j):
    return sum(prod(t) for t in combinations(V, j))


s2, s3, s4, s5, s6 = map(elem6, range(2, 7))
H = m * lam**2 - s3 * lam + s5
Z = lam**3 - lam**2 * s2 + lam * s4 - s6
Q = lam * H - m * Z


def negative_det(mat):
    rows = {0: lam**0}
    for row in mat:
        new = {}
        for mask, v in rows.items():
            for j, y in enumerate(row):
                if (mask >> j) & 1 or not y:
                    continue
                k = mask | (1 << j)
                new[k] = new.get(k, 0) + v * y * (-1) ** ((mask >> j).bit_count())
        rows = new
    return -rows[(1 << len(mat)) - 1]


def data():
    u = [sum(V[j] * strip(K, i).get(1 << j, 0) for j in R) for i in R]

    def gram(f):
        l = [strip(f, i) for i in R]
        return [
            [
                sum(
                    v * l[j].get(k, 0) * prod(V[d] for d in R if k >> d & 1)
                    for k, v in l[i].items()
                )
                for j in R
            ]
            for i in R
        ]

    return gram(K), gram(T), u


def determinant(t):
    A, B, u = data()
    if t is None:
        c, d = 1, 0
    else:
        c, d = t, 1
    mat = [
        [
            (lam * (c + d * m) if i == j else 0) - V[i] * (c * A[i][j] + d * B[i][j])
            for j in R
        ]
        + [V[i], V[i] * u[i]]
        for i in R
    ]
    mat.extend([[1] * 6 + [0, 0], [(c * Z + d * lam * H) * v for v in u] + [0, Q]])
    return negative_det(mat)


def expand(P):
    from math import comb

    n = int(P.degrees()[6])
    rows = [{} for _ in range(n + 1)]
    for k, v in P.terms():
        rows[int(k[6])][k[:6] + (0, 0)] = v
    L = [ctx.from_dict(row) for row in rows]
    for j in range(n, -1, -1):
        a = 0 * lam
        b = 0 * lam
        for i in range(n, j - 1, -1):
            b, a = comb(i, j) * L[i] * m ** (n - i) - m * s5 * a, b + s3 * a
        pos = ctx.from_dict({k: v for k, v in a.terms() if v > 0})
        q = b + s3 * a
        z = 9 * s3 * q - 10 * m * s5 * pos
        yield j, q, z


def check():
    for t in (None, sum(V[3:])):
        P = determinant(t)
        assert P.degrees()[6] == 7
        z = [v for _, _, v in expand(P)]
        counts = [len(v) for v in z]
        assert counts == (
            [118, 893, 3004, 7461, 15842, 30183, 53092, 64654]
            if t is None
            else [2534, 12746, 27535, 52187, 90938, 148705, 231161, 332389]
        )
        print(counts, flush=True)
        for i, v in enumerate(z):
            assert v
            if i == 1 and t is not None:
                n = ctx.from_dict({k: b for k, b in v.terms() if b < 0})
                D = 4 * z[0] * z[2] - n**2
                assert (len(n), len(D)) == (49, 208373)
                print(len(n), len(D), flush=True)
                assert D and all(b > 0 for _, b in D.terms())
            else:
                assert all(b > 0 for _, b in v.terms())


if __name__ == "__main__":
    check()
