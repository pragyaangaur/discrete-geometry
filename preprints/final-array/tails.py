"""Check the rational Bernstein certificates of Paper 147, Theorem 7."""

from itertools import pairwise
from math import comb, factorial

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")
R = fmpq_mpoly_ctx.get(("x", "y", "v"))
x, y, v = R.gens()


def sn(p, n=11):
    return sum((-1) ** (i // 2) * p**i / factorial(i) for i in range(1, n + 1, 2))


def cs(p, n=12):
    return sum((-1) ** (i // 2) * p**i / factorial(i) for i in range(0, n + 1, 2))


def avg(p):
    """Integrate exactly with respect to v on the unit interval."""
    return sum(
        Q(1, int(k) + 1) * a * x ** int(i) * y ** int(j) for (i, j, k), a in p.terms()
    )


def polys(case):
    """Each yield is one sufficient group of polynomial inequalities."""
    if case == 0:
        d = x
        ell = y
        t = d + ell
        z = 2 * ell * v
        A = d * d + 2 * ell * avg(
            (d + ell * v) * (1 + cs(z, 10) + (d + ell * v) * sn(z))
        )
        B = 2 * ell * avg((d + ell * v) * sn(z))
        J = 3 * sn(2 * ell, 13) / 2 + t * (2 - cs(2 * ell, 10)) + d
        H = 1 - cs(2 * ell, 10)
        L = 36 * (A - t * t / 3) - 7 * t * J
        U = 36 * B - 7 * t * H
        yield [L + (Q(3, 2) - d) * U, d * L + U]
        return
    if case == 1:
        t = y
        z = 2 * (x + t * v)
        e = 2 * (x + t)
        M = 1 + cs(z, 10)
        H = 1 - cs(e, 10)
        a = cs(x)
        b = sn(x)
        g = sn(2 * x)
    else:
        t = x * y
        z = 2 * (x - t * v)
        e = 2 * (x - t)
        M = 1 - cs(z)
        H = 1 + cs(e)
        a = sn(x, 13)
        b = cs(x, 10)
        g = sn(2 * x)
    A = 2 * avg(v * (M + t * v * sn(z)))
    B = 2 * avg(v * sn(z))
    J = (3 * sn(e, 13) - g) / 2 + t * (1 + H)
    for p, q in [(6 * t, 7), (b, a), (6 * t * a + 7 * b, 14 * a)]:
        L = 6 * p * (A - a * a / 3) - q * J
        U = 6 * p * B - q * H
        yield [a * L + 2 * (1 + b) * U, U, 3 * A - a * a]


def bern(p, X, Y):
    """Power basis to tensor Bernstein basis on [0,X] times [0,Y]."""
    m, n = map(int, p.degrees()[:2])
    q = p.compose(x * X, y * Y, 0 * v)
    a = [[0] * (n + 1) for i in range(m + 1)]
    for (i, j, k), b in q.terms():
        assert not k
        i = int(i)
        j = int(j)
        a[i][j] = b / (comb(m, i) * comb(n, j))
    A = [
        [sum(row[j] * comb(h, j) for j in range(h + 1)) for h in range(n + 1)]
        for row in a
    ]
    return [
        [sum(A[j][ell] * comb(h, j) for j in range(h + 1)) for ell in range(n + 1)]
        for h in range(m + 1)
    ]


def half(A):
    """Bisect the second coordinate, then transpose for the next level."""
    left = []
    right = []
    for row in A:
        ell = []
        r = []
        while row:
            ell.append(row[0])
            r.append(row[-1])
            row = [(a + b) * Q(1, 2) for a, b in pairwise(row)]
        left.append(list(ell))
        right.append(r[::-1])
    return tuple([list(row) for row in zip(*q)] for q in (left, right))


def walk(P, case, a, b, s, t, d=0):
    if case == 1 and a + b >= Q(11, 7):
        return [1, 0]
    for group in P:
        if all(all(min(row) >= 0 for row in A) for A in group):
            return [1, 0]
    assert d < 13, (case, a, b, s, t)
    sides = [[half(A) for A in group] for group in P]
    ans = [0, 0]
    for j in range(2):
        child = [[q[j] for q in group] for group in sides]
        n, h = walk(child, case, b + j * t / 2, a, t / 2, s, d + 1)
        ans = [ans[0] + n, max(ans[1], h + 1)]
    return ans


if __name__ == "__main__":
    for i, (X, Y) in enumerate(
        [(Q(1), Q(11, 7)), (Q(4, 5), Q(11, 7)), (Q(4, 5), Q(1))]
    ):
        P = [[bern(p, X, Y) for p in g] for g in polys(i)]
        result = walk(P, i, Q(0), Q(0), X, Y)
        assert result == [[1, 0], [29, 13], [1, 0]][i]
        print(i, result, flush=True)
