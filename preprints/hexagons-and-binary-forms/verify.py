"""Two directions of the marked hexagon correspondence, using integers only."""

from collections import defaultdict, Counter
from math import gcd, isqrt
from itertools import product
from sys import argv

if not __debug__:
    raise RuntimeError("Enable assertions")


def mul(x, y):
    a, b, c, d = x
    f, g, h, k = y
    return (
        a * f - b * g - c * (h + k) - d * k,
        a * g + b * f + b * g + c * k - d * h,
        a * h - b * k + c * (f + g) + d * g,
        a * k + b * h + b * k - c * g + d * f,
    )


def star(x):
    a, b, c, d = x
    return a + b, -b, -c, -d


def norm(x):
    a, b, c, d = x
    return a * a + a * b + b * b + c * c + c * d + d * d


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def scale(n, x):
    return tuple(n * a for a in x)


def divide(x, n):
    assert all(a % n == 0 for a in x)
    return tuple(a // n for a in x)


def centred(v, n):
    a, b, c, d = v

    def pair(i, j):
        return min(
            (
                (i - n * x, j - n * y)
                for x in [i // n, i // n + 1]
                for y in [j // n, j // n + 1]
            ),
            key=lambda w: w[0] ** 2 + w[0] * w[1] + w[1] ** 2,
        )

    return pair(a, b) + pair(c, d)


def divisor(x, y):
    while norm(y):
        n = norm(y)
        v = mul(star(y), x)
        k = divide(add(v, scale(-1, centred(v, n))), n)
        x, y = y, add(x, scale(-1, mul(y, k)))
        assert norm(y) < n
    return x


one = (1, 0, 0, 0)
pi = (-1, 2, 0, 0)
units = [u for u in product(range(-1, 2), repeat=4) if norm(u) == 1]
assert len(units) == 12


def element(t, a, b):
    return (-(t // 2), t, a, b)


def pure(x):
    return add(x, scale(-1, star(x)))


def reduce_form(a, b, c):
    while True:
        k = (a - b) // (2 * a)
        a, b, c = a, b + 2 * k * a, c + b * k + a * k * k
        if a <= c:
            return (a, abs(b) if a == c else b, c)
        a, b, c = c, -b, a


def forward(T, U):
    X, Y = pure(U), pure(T)
    for u in units:
        v = mul(pi, u) if norm(Y) % 3 == 0 else u
        q = add(mul(X, v), mul(v, Y))
        if norm(Y) % 3 == 0:
            q = divide(q, 3)
        if norm(q) % 3:
            break
    assert norm(q) % 3
    q = divide(q, gcd(*q))
    assert mul(U, q) == mul(q, T)
    a = norm(q)
    w = mul(q, T)
    # Apply the same Bezout operations to q and qT modulo a.
    g, s = a, 0
    for y, x in zip(q, w):
        while y:
            k = g // y
            g, y = y, g - k * y
            s, x = x, s - k * x
    assert abs(g) == 1
    s = (s * g) % a
    z = add(T, scale(-s, one))
    r = divide(mul(q, z), a)
    assert mul(U, r) == mul(r, T) and mul(star(q), r) == z
    return reduce_form(a, 2 * z[0] + z[1], norm(r))


def marked(T, form):
    a, b, c = form
    if a % 3 == 0:
        if c % 3:
            a, b, c = c, -b, a
        else:
            a, b, c = a + b + c, b + 2 * c, c
    assert a % 3
    z = divide(add(scale(b, one), pure(T)), 2)
    g = divisor(scale(a, one), z)
    assert norm(g) == a
    q = star(g)
    r = divide(mul(q, z), a)
    assert norm(r) == c
    for u in units:
        Q, R = mul(u, q), mul(u, r)
        assert mul(star(Q), R) == z
        U = divide(mul(mul(Q, T), star(Q)), a)
        assert mul(U, R) == mul(R, T)
        yield U


def run(limit):
    triples = defaultdict(list)
    forms = defaultdict(list)
    m = isqrt(limit // 3)
    for t, a, b in product(range(-m, m + 1), repeat=3):
        D = 3 * t * t + 4 * (a * a + a * b + b * b)
        if D <= limit and D % 9 and (a - b) % 3 != 2:
            triples[D].append(element(t, a, b))
    for a in range(1, m + 1):
        for b in range(1 - a, a + 1):
            for c in range(a, (limit + b * b) // (4 * a) + 1):
                if a == c and b < 0:
                    continue
                D = 4 * a * c - b * b
                if D % 9 and D % 3 != 2:
                    forms[D].append((a, b, c))
    assert triples.keys() == forms.keys()
    for D, L in forms.items():
        T = min(u for u in triples[D] if gcd(*u[1:]) == 1)
        seen = set()
        for F in L:
            a, b, c = F
            count = Counter(marked(T, F))
            w = 6 if a == b == c else 4 if a == c and b == 0 else 2
            assert set(count.values()) == {w}
            for U in count:
                assert U not in seen and forward(T, U) == F
                seen.add(U)
        assert seen == set(triples[D])
    print(
        "Discriminants, forms, selected triples:",
        len(forms),
        sum(map(len, forms.values())),
        sum(map(len, triples.values())),
    )
    print("Both directions passed")


if __name__ == "__main__":
    run(int(argv[1]) if len(argv) > 1 else 3000)
