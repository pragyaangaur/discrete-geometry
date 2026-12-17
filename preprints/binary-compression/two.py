"""Rebuild the compressed five-axis tests in Section 10 of Paper 148."""

import json
from itertools import combinations, permutations
from math import comb, prod
from pathlib import Path

from flint import fmpz_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")
ring = fmpz_mpoly_ctx.get(tuple("bcdeZft"))
b, c, d, e, Z, f, t = ring.gens()
m = b + c + d + e
R = 1 - b * c - b * d - c * d
H = b + c + d - b * c * d
h = R + Z * H
r = R * Z - H
Q = h - m * r


def sign(order):
    return (-1) ** sum(i > j for i, j in combinations(order, 2))


def alternate(values, *args):
    if len(set(args)) < len(args):
        return 0
    return sign(args) * values.get(tuple(sorted(args)), 0)


def det(M):
    return sum(
        sign(p) * prod(row[j] for row, j in zip(M, p))
        for p in permutations(range(len(M)))
        if all(row[j] for row, j in zip(M, p))
    )


def cleared(epsilon, slope=False, outward=False):
    # The five weights are b,c,d,e and f=(1-eZ)/e. The auxiliary axis
    # is outside the zero-sum constraint and the direction of the block.
    I = range(5)
    weights = [b, c, d, e, f]
    K = dict(zip(combinations(range(4), 2), (1, 1, 1, 0, 1, 1)))
    if outward:
        K[0, 1], K[1, 2] = 0, 1
    K[3, 4] = 1
    T = dict(zip(combinations(range(4), 3), (epsilon, 0, 1, 1)))
    if outward:
        T[0, 1, 3], T[1, 2, 3] = 1, 0
    for i in range(3):
        T[i, 3, 4] = 1
    u = [sum(weights[i] * alternate(K, i, j) for i in range(4)) for j in I]
    rows = []
    for i in I:
        row = []
        for j in I:
            V = sum(weights[l] * alternate(K, i, l) * alternate(K, j, l) for l in I)
            M = sum(
                weights[l] * weights[o] * alternate(T, i, l, o) * alternate(T, j, l, o)
                for l, o in combinations(I, 2)
            )
            row.append(
                (1 if slope else m + e) * int(i == j)
                - weights[i] * (V if slope else M + e * V)
            )
        rows.append(row + [weights[i] * u[i], weights[i] * int(i < 4)])
    rows.append([(r if slope else h + e * r) * x for x in u] + [Q, 0])
    rows.append([1, 1, 1, 1, 0, 0, 0])
    p = -det(rows)
    power = int(p.degrees()[5])
    q = sum(
        v
        * prod(x ** int(j) for x, j in zip((b, c, d, e, Z), k))
        * (1 - e * Z) ** int(k[5])
        * e ** (power - int(k[5]))
        for k, v in p.terms()
    )
    out = q // e ** (power + 2)
    assert q == out * e ** (power + 2)
    return out


# From here Z is an indeterminate for the interpolation parameter u.
def parts(p):
    assert max(int(k[4]) for k, v in p.terms()) <= 3
    numerator = 9 - 4 * Z * e**2
    denominator = e * (9 - Z**2 * e**2)
    q = sum(
        v
        * prod(x ** int(j) for x, j in zip((b, c, d, e), k))
        * numerator ** int(k[4])
        * denominator ** (3 - int(k[4]))
        for k, v in p.terms()
    )
    groups = [{} for _ in range(8)]
    for k, v in q.terms():
        degree = int(sum(k[:4]))
        assert 8 <= degree <= 22 and degree % 2 == 0 and not k[5] and not k[6]
        groups[(degree - 8) // 2][k] = v
    return [ring.from_dict(l) for l in groups]


def lift(p, n):
    # Replace u by f/(1+f) and multiply by (1+f)^n.
    result = [{} for _ in range(n + 1)]
    for k, v in p.terms():
        assert not k[5] and not k[6] and k[4] <= n
        result[int(k[4])][(*k[:4], 0, 0, 0)] = v
    return sum(
        ring.from_dict(g) * f**i * (1 + f) ** (n - i) for i, g in enumerate(result) if g
    )


L = 9 * (b * c * d + e * (b * c + b * d + c * d)) + Z * e**2 * (4 * (b + c + d) + Z * e)
U = 9 * Z * e**2 * (4 * b * c * d + Z * e * (b * c + b * d + c * d))


def bounds(epsilon):
    p = cleared(epsilon)
    assert cleared(epsilon, True) == (Z**2 + 1) * c * d * (c + d) * (
        h + c * d * (1 + b * Z)
    ) * (1 + b * b)
    # The other deletion pattern exchanges b and d and negates epsilon.
    def swap(poly):
        return ring.from_dict({(k[2], k[1], k[0], *k[3:]): v for k, v in poly.terms()})

    assert cleared(-epsilon, True, True) == swap(cleared(epsilon, True))
    assert cleared(-epsilon, outward=True) == swap(p)
    F = parts(p)
    for j in range(8):
        # Reduce the coefficient of shift^(7-j) by root^2=L*root-m*U.
        a = 0 * b
        z = comb(7, 7 - j) * F[0]
        for i in range(1, j + 1):
            a, z = z + L * a, comb(7 - i, 7 - j) * F[i] * (9 * m) ** i - m * U * a
        A = 0 * b + lift(a, 2 * j + 6)
        value = lift(z, 2 * j + 6) + lift(L * a, 2 * j + 6)
        positive = ring.from_dict({k: v for k, v in A.terms() if v > 0})
        yield lift(L, 2) * value - 2 * m * lift(U, 2) * positive


def verify(epsilon, rows):
    # The archive omits the unused fifth variable and records a midpoint
    # and one endpoint. The other endpoint is fixed by reflection.
    def exponent(p):
        assert len(p) == 6 and all(type(i) is int and i >= 0 for i in p)
        return (*p[:4], 0, *p[4:])

    low = 0 * b
    counts = []
    for j, p in enumerate(bounds(epsilon)):
        counts.append(len(p))
        if j <= 3:
            low += p * t**j
        else:
            assert all(v > 0 for k, v in p.terms())
            if j == 7:
                assert any(k[5] == 0 for k, v in p.terms())
    coeff = {tuple(map(int, k)): int(v) for k, v in low.terms()}
    for x, y, n in rows:
        x, y = exponent(x), exponent(y)
        z = tuple(2 * i - j for i, j in zip(x, y))
        assert type(n) is int and n > 0 and min(z) >= 0
        coeff[x] += 2 * n
        coeff[y] -= n
        coeff[z] -= n
    assert min(coeff.values()) >= 0
    print(epsilon, counts, len(rows), "squares", flush=True)


if __name__ == "__main__":
    cert = json.loads(Path(__file__).with_name("two.json").read_text())
    for epsilon in (-1, 1):
        verify(epsilon, cert[str(epsilon)])
