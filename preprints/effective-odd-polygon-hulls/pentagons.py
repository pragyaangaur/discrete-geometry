"""Exact eventual pentagon calculation. Run with python3 pentagons.py."""

from functools import lru_cache, cmp_to_key
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")
k = 5


def solve(T, res):
    N = 10 * T + res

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

    def coeff(p):
        a, b, c, d, e = p
        return b + e, c + d

    def sign(p, axis):
        a, b, c, d, e = p
        u, v = coeff(p) if axis else (2 * a - c + d, b + c - d - e)
        # sign of u + v*(1+sqrt(5))/2
        x = 2 * u + v
        if x * v >= 0:
            return int(x + v > 0) - int(x + v < 0)
        return (1 if x > 0 else -1) * (1 if x * x > 5 * v * v else -1)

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

    def area(p, b, a=0, tilt=0):
        pts = set()

        def cell(x, i):
            for j in range(k):
                pts.add(add(x, unit(1 + i + 2 * j)))

        x = zero
        cell(x, 0)

        def pair(x, i, j, n):
            if n:
                d = add(step(i), step(j))
                y = add(x, step(i))
                cell(y, j)
                cell(add(y, times(d, n - 1)), j)
                x = add(x, times(d, n))
                cell(x, i)
            return x

        x = pair(x, 0, -1, a)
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
        if N % 2:
            x = pair(x, k, k + 1, b)
        else:
            x = add(x, step(k))
            cell(x, k + 1)
            x = pair(x, k + 1, k, b)
        diff = zero
        if N % 2 and tilt:
            # scaled signed horizontal bridge offset times the vertical face length
            diff = sub(unit(2), times(unit(1), 2))
            for i, v in enumerate(x):
                diff = sub(diff, times(add(unit(i + 1), unit(1 - i)), v))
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
        if tilt and tilt * sign(diff, 1) < 0:
            return add(a, times(diff, tilt))
        return a

    winners = set()
    best = zero
    for e in range(1 + N % 2):
        base = (N - k - (1 - N % 2)) // 2 - e

        def counts(z):
            return tuple(
                base // 5 + int(i < base % 5) + v - u
                for i, (u, v) in enumerate(zip((0,) + z, z + (0,)))
            )

        dirs = [
            times(t, s) for t in product([0, 1], repeat=4) if any(t) for s in [1, -1]
        ]
        for tilt in ([1, -1] if N % 2 else [0]):

            @lru_cache(None)
            def val(z):
                p = counts(z)
                assert max(abs(i - T) for i in p) < 100
                return area(p, e, tilt=tilt)

            z = (0,) * 4
            while True:
                t = next(
                    (
                        add(z, d)
                        for d in dirs
                        if sign(sub(val(add(z, d)), val(z)), 1) > 0
                    ),
                    None,
                )
                if t is None:
                    break
                z = t
            queue = [z]
            seen = {z}
            for x in queue:
                for d in dirs:
                    y = add(x, d)
                    delta = sign(sub(val(y), val(z)), 1)
                    assert delta <= 0
                    if not delta and y not in seen:
                        queue.append(y)
                        seen.add(y)
            comp = sign(sub(val(z), best), 1)
            if comp > 0:
                best = val(z)
                winners = set()
            if comp >= 0:
                winners.update((counts(x), e) for x in seen)
    out = []
    for p, e in sorted(winners):
        assert sign(sub(area(p, e), best), 1) == 0
        a = area(p[:-1] + (p[-1] - 1,), e, 1)
        d = None if N % 2 and not e else area((p[0] - 1,) + p[1:], e + 1)
        out.append(
            (
                tuple(i - T for i in p),
                e,
                sign(sub(a, best), 1),
                None if d is None else sign(sub(d, best), 1),
            )
        )
    return coeff(best), out


if __name__ == "__main__":
    t = 500**120
    for r in range(10):
        (a, x), (b, y), (c, z) = [solve(t + i, r) for i in range(3)]
        assert x == y == z

        def poly(a, b, c):
            u = (c - 2 * b + a) // 2
            assert c - 2 * b + a == 2 * u
            v = b - a - u * (2 * t + 1)
            return u, v, a - u * t * t - v * t

        result = [poly(*v) for v in zip(a, b, c)]
        assert all(
            e == 0 and left == (0 if r % 2 else -1) and right == (None if r % 2 else -1)
            for q, e, left, right in x
        )
        assert len(x) == [1, 2, 1, 1, 2, 1, 3, 2, 1, 2][r]
        assert all(
            (q[:4][::-1] + q[-1:] if r % 2 else q[::-1]) in {row[0] for row in x}
            for q, *_ in x
        )
        print(r, result, x, flush=True)
