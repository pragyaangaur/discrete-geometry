"""Integer polynomial check of the omitted weight bound in Section 10."""
from flint import fmpz_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions.")

ring = fmpz_mpoly_ctx.get(("t", "x"))
t, x = ring.gens()
s = 2 * t + x * (1 - t**2)
u = 1 - t**2 - 2 * x * t
d = (1 + x**2) * (1 + t**2) ** 2


def transform(p, a, b, c, e):
    """Clear denominators in p(a/b,c/e) using its two actual degrees."""
    m, n = map(int, p.degrees())
    return sum(
        v * a**int(i) * b**(m - int(i)) * c**int(j) * e**(n - int(j))
        for (i, j), v in p.terms()
    )


def cases():
    for high in (False, True):
        if high:
            A = t * (15 * t**2 + 9)
            B = 3 * A - 2 * (15 * t**2 + 4)
            D = 7 * (3 * t**2 + 1)
            N = 22 * (3 * t**2 + 1) - 42 * t
        else:
            A, B = 3 + t**2, 6 * t
            D, N = 15 + 9 * t**2, 2 * t * (15 + 4 * t**2)
            p = 2 * s**2 * D - (x + t) * ((s * u + x * (1 + t**2) ** 2) * D + N * d)
            z = transform(p, t, 1, x * (1 - t**2), 2 * t * (1 + x))
            yield transform(z, t, 1 + t, x, 1)
        q = (2 * s * A - B * u) ** 2 * D - 2 * A**2 * (x + t) * (
            (s * u + x * (1 + t**2) ** 2) * D + N * s**2
        )
        if high:
            z = transform(q, t, 1, 2 * t * x, (t**2 - 1) * (1 + x))
            yield transform(z, t + 1, 1, x, 1)
        else:
            z = transform(q, t, 1, x + 1 - t**2, 2 * t)
            yield transform(z, t, 1 + t, x, 1)
            yield q.compose(0 * t + 1, x)


if __name__ == "__main__":
    for poly in cases():
        assert poly and all(v > 0 for k, v in poly.terms())
        print(poly.degrees(), len(poly))
