"""Exact reduced-list maximum. The theorem gives no onset threshold."""

from functools import lru_cache, cmp_to_key
from fractions import Fraction as Q
from math import factorial
from sys import argv


@lru_cache(None)
def cyclotomic(n):
    poly = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        f = cyclotomic(d)
        q = [0] * (len(poly) - len(f) + 1)
        for j in reversed(range(len(q))):
            q[j] = poly[j + len(f) - 1]
            for i, c in enumerate(f):
                poly[i + j] -= q[j] * c
        assert not any(poly)
        poly = q
    return poly


def compositions(n, k):
    if n < 0:
        return
    if k == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for p in compositions(n - i, k - 1):
            yield (i,) + p


def search(k, N):
    if not __debug__ or k < 5 or k % 2 == 0 or N < k:
        raise ValueError("Use assertions, odd k >= 5, N >= k")
    f = cyclotomic(2 * k)

    def add(a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(a, b):
        return tuple(x - y for x, y in zip(a, b))

    def times(a, t):
        return tuple(x * t for x in a)

    def unit(i):
        return tuple((1 if i % (2 * k) < k else -1) * int(j == i % k) for j in range(k))

    zero = (0,) * k

    def step(i):
        return add(unit(i - 1), unit(i + 1))

    @lru_cache(None)
    def trig(n, axis):
        def atan(x):
            return sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(n))

        pi = 16 * atan(Q(1, 5)) - 4 * atan(Q(1, 239))
        scale = 10 ** (n // 2)
        assert 20 * Q(1, 5) ** (2 * n + 1) + Q(4) ** (2 * n) / factorial(2 * n) < Q(
            1, 2 * scale
        )

        def value(i):
            t = pi * i / k
            return round(
                scale
                * sum(
                    (-1) ** j * t ** (2 * j + axis) / factorial(2 * j + axis)
                    for j in range(n)
                )
            )

        return [value(i) for i in range(k)]

    def sign(p, axis):
        n = 20
        while True:
            c = sum(a * b for a, b in zip(p, trig(n, axis)))
            if abs(c) > sum(map(abs, p)):
                return 1 if c > 0 else -1
            if n == 20:
                r = [0] * k
                for i, t in enumerate(p):
                    r[i] += t
                    r[(-i) % k] += t * (-1 if i else 1) * (-1 if axis else 1)
                for j in reversed(range(k - len(f) + 1)):
                    t = r[j + len(f) - 1]
                    for i, a in enumerate(f):
                        r[j + i] -= t * a
                if not any(r):
                    return 0
            n *= 2

    def compare(x, y):
        p = sub(x, y)
        return sign(p, 0) or sign(p, 1)

    def cross(x, y):
        a = [0] * k
        for i, v in enumerate(x):
            if v:
                for j, w in enumerate(y):
                    a[(j - i) % k] += v * w * (1 if j >= i else -1)
        return tuple(a)

    def area(p, b):
        pts = set()

        def cell(x, i):
            for j in range(k):
                pts.add(add(x, unit(1 + i + 2 * j)))

        x = zero
        cell(x, 0)
        for j, l in enumerate(p):
            x = add(x, step(j))
            cell(x, j + 1)
            if l:
                y = add(x, step(j + 1))
                u = add(step(j + 1), step(j))
                cell(y, j)
                cell(add(y, times(u, l - 1)), j)
                x = add(x, times(u, l))
                cell(x, j + 1)
        if not N % 2 or b:
            x = add(x, step(k))
            cell(x, k + 1)
        if b:
            cell(add(x, step(k + 1)), k + 2)
        P = sorted(pts, key=cmp_to_key(compare))

        def chain(L):
            h = []
            for z in L:
                if h and not compare(z, h[-1]):
                    continue
                while (
                    len(h) > 1 and sign(cross(sub(h[-1], h[-2]), sub(z, h[-1])), 1) <= 0
                ):
                    h.pop()
                h.append(z)
            return h[:-1]

        H = chain(P) + chain(P[::-1])
        a = zero
        for x, y in zip(H, H[1:] + H[:1]):
            a = add(a, cross(x, y))
        return a

    best = zero
    winners = []
    for b in range(N % 2 + 1):
        for p in compositions((N - k - (1 - N % 2)) // 2 - b, k):
            a = area(p, b)
            d = sign(sub(a, best), 1)
            if d > 0:
                best = a
                winners = []
            if d >= 0:
                winners.append((p, b))
    print("Coefficients of sin(j*pi/k) in 8*cos(pi/k)^2 times area:", best)
    print("Maximizing reduced (p,b):", winners)


if __name__ == "__main__":
    search(*map(int, argv[1:]))
