"""Integer coefficient proof for Paper 147, Theorem 7."""

from flint import fmpz_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(("t", "s", "h"))
t, s, h = ctx.gens()


def substitute(poly, index, num, den):
    """Clear exactly the degree in the substituted variable."""
    degree = int(poly.degrees()[index])
    rows = [{} for _ in range(degree + 1)]
    for key, value in poly.terms():
        rows[int(key[index])][key[:index] + (0,) + key[index + 1 :]] = value
    return sum(
        ctx.from_dict(row) * num**j * den ** (degree - j)
        for j, row in enumerate(rows)
        if row
    )


def raw():
    d, e = 2 * t, 1 - t * t
    X, Y = e + d * s, e - d * s
    A, B = d - e * s, d + e * s
    H = (1 + t * t) ** 2 * (1 + s * s)
    # P/15 and Q/15 enclose delta.
    P = 60 * t - 20 * t**3
    Q = P + 12 * t**5
    R = 15**6
    L = 15**5 * P + 5 * P**3 * 15**2 * h
    G = 15**5 * Q - 10 * P**3 * 15**2 * h + 2 * Q**5 * h**2
    # U/V is the reduced outside mass. J0/(2RH) bounds J.
    U = R * (X * B + Y * A) + L * A * B
    V = R * A * B
    J0 = 2 * R * d * e * (1 - s * s) + G * H
    N = U * J0
    D = U * 2 * R * H + V * J0
    return (
        2 * L * H - J0,
        3 * ((R * Y + B * L) * D - R * B * N) * (L * D - R * N)
        - (1 + 2 * h) * R**2 * B * N**2,
    )


def certificates():
    for poly in raw():
        for a, b, c, g in [
            (2 * t, 1 - t * t, t, 2 * (1 + t)),
            (1 - t * t, 2 * t, 1 + 3 * t, 3 * (1 + t)),
        ]:
            p = substitute(poly, 1, a * s, b * (1 + s))
            p = substitute(p, 2, h, 4 * (1 + h))
            yield substitute(p, 0, c, g)


if __name__ == "__main__":
    for p, count in zip(certificates(), (279, 306, 7584, 8400), strict=True):
        if len(p) != count or any(v <= 0 for _, v in p.terms()):
            raise ArithmeticError("Residual weight certificate failed")
        print(count, "positive coefficients")
