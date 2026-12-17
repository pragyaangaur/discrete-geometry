from math import comb
from itertools import zip_longest


class P(tuple):
    def __add__(self, b):
        if isinstance(b, int):
            b = (b,)
        return P(i + j for i, j in zip_longest(self, b, fillvalue=0))

    __radd__ = __add__

    def __mul__(self, b):
        if isinstance(b, int):
            return P(i * b for i in self)
        v = [0] * (len(self) + len(b) - 1)
        for i, c in enumerate(self):
            for j, d in enumerate(b):
                v[i + j] += c * d
        return P(v)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __pow__(self, n):
        return self * (self ** (n - 1)) if n else P([1])


def cof(A):
    def c(i, j):
        return A[(i % 3) * 3 + j % 3]

    return [
        c(i + 1, j + 1) * c(i + 2, j + 2) - c(i + 1, j + 2) * c(i + 2, j + 1)
        for i in range(3)
        for j in range(3)
    ]


def dot(A, B):
    return sum(x * y for x, y in zip(A, B))


def mul(B, A):
    return [
        sum(B[i * 3 + k] * A[k * 3 + j] for k in range(3))
        for i in range(3)
        for j in range(3)
    ]


def tr(B):
    return [B[(j % 3) * 3 + j // 3] for j in range(9)]


def cross(A, B):
    return [
        x - y - z for x, y, z in zip(cof([a + b for a, b in zip(A, B)]), cof(A), cof(B))
    ]


t = P((0, 1))


def residual(B, C, d, N, g):
    A = cof(N)
    m = dot(N[:3], A[:3])
    F = g**3 + t * g * g * dot(N, B) + t * t * g * dot(A, C) + t**3 * d * m
    D = g**6 + t * g**4 * dot(N, N) + t * t * g * g * dot(A, A) + t**3 * m * m
    G = [g * g * b + t * g * e + t * t * d * a for b, e, a in zip(B, cross(C, N), A)]
    V = mul(mul(N, tr(N)), G)
    return F, D, [g * g * h + t * v - F * n for h, v, n in zip(G, V, N)]


def approx(B, C, d, k, l):
    g = 1 + k * t + l * t * t
    N = [g * b for b in B]
    for i in (1, 2):
        _, _, W = residual(B, C, d, N, g)
        N = [n + w[i] * t**i for n, w in zip(N, W)]
    return N, g


def positive(A, n):
    m = len(A) - 1
    U = [x * n ** (m - i) for i, x in enumerate(A)]
    return all(
        sum(comb(m - i, j - i) * U[i] for i in range(j + 1)) >= 0 for j in range(m + 1)
    )


def check(B, C, d, n, k, l):
    N, g = approx(B, C, d, k, l)
    F, D, W = residual(B, C, d, N, g)
    e = (1 + t) * (1 + 8 * t + t * t)
    h = 9 * t * t * (1 + t) ** 2

    def quad(x, y):
        return x * x - e * x * y + h * y * y

    u = F * F * g**4 + 4 * t * (g * g + t * dot(N, N)) * dot(W, W)
    return (
        positive(-quad(u, D * g**4), n)
        and positive(8 * F * F - 3 * e * D, n)
        and positive(quad(4 * F * F, 3 * D), n)
    )
