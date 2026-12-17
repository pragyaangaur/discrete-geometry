"""Exact polynomial checks for the exceptional seven-step array."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
from region import verify_region

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


class Poly(dict):
    # Each exponent has eight bits. Degrees before reduction are at most
    # 80. Each cubic replacement lowers the first exponent and adds at
    # most 20 to the total degree, and there are at most three along a term.
    def __add__(self, other):
        if isinstance(other, int):
            other = {0: other}
        result = Poly(self)
        for k, v in other.items():
            result[k] = result.get(k, 0) + v
            if not result[k]:
                del result[k]
        return result

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            other = {0: other}
        out = {}
        for i, v in self.items():
            for j, w in other.items():
                out[i + j] = out.get(i + j, 0) + v * w
        return Poly({k: v for k, v in out.items() if v})

    __rmul__ = __mul__

    def __pow__(self, n):
        result = Poly({0: 1})
        for _ in range(n):
            result = result * self
        return result


Y, F, G, x, y, t, q = [Poly({1 << (8 * i): 1}) for i in range(7)]


def determinant():
    a, b, p = x * F, y * F, t - q
    L = 1 + b * G
    R = L + a * G
    X = F * L + G * (1 + F)
    D = (1 + F) * (1 + a * F**2)
    K = Y * (D - a * p * F * G)
    T = a * p * F * G * (1 + F)
    W = K * G - a * L * F * D
    # Matrix in coordinates r,v,j,h,k after positive row scalings
    mat = [
        [
            K * (1 + F) - X * p * D - R * (1 + F) * D + 2 * T,
            -K * F - R * D,
            R * (1 + F) * D,
            -p * L * F * D,
            X * p * D - T,
        ],
        [
            a * (-K * F - R * D),
            K * (1 + a * F) + a * (W - R * D),
            a * (R * D - W),
            0,
            0,
        ],
        [
            b * R * (1 + F) * D,
            b * (R * D - W),
            K + b * (W - R * (1 + F) * D),
            b * p * L * F * D,
            0,
        ],
        [-L * F * D, 0, L * F * D, K - (X * t - p * F * G) * D, 0],
        [q * (X * D - a * F * G * (1 + F)), 0, 0, 0, K - X * q * D],
    ]
    table = {0: Poly({0: 1})}
    for row in reversed(mat):
        next_table = {}
        for mask, minor in table.items():
            for j, entry in enumerate(row):
                if not entry or (mask >> j) & 1:
                    continue
                key = mask | (1 << j)
                sign = (-1) ** ((mask & ((1 << j) - 1)).bit_count())
                next_table[key] = next_table.get(key, Poly()) + sign * entry * minor
        table = next_table
    return table[31]


def reduce_cubic(d):
    h = [1, 1, t, q]
    for z in (x * F, y * F):
        h = [a + b * z for a, b in zip(h + [0], [0] + h)]
    s = F + G + F * G * h[1]
    E = h[1] + (F + G) * h[2] + F * G * h[3]
    B = s * (h[3] + (F + G) * h[4] + F * G * h[5])
    C = s * s * h[5]
    for i in (5, 4, 3):
        coeff = Poly({k - 3: v for k, v in d.items() if k % 256 == i})
        d = d + (E * Y**2 - B * Y + C - Y**3) * coeff
    return d


def verify_remainder(rem):
    negative = Counter()
    lead = Poly()
    for k, v in rem.items():
        l, f, g, i, j, m, n = [(k >> (8 * h)) % 256 for h in range(7)]
        assert 0 <= l <= 2 and i >= 1 and g >= 1 and f + g >= 4
        if f + g == 4:
            lead[k] = v
            continue
        assert i - 1 + j + m + n >= 2
        if v < 0:
            den = (
                250 ** (f + g - 5)
                * 200 ** (g - 1 + i - 1)
                * 3 ** (i - 1 + j + m + n - 2)
                * 9**n
            )
            negative[den] -= v
    p = t - q
    assert lead == x * F**2 * G * Y**2 * (
        F * ((y - p) ** 2 + 2 * q * p + x * (y - p)) + G * (t * t - q * q)
    )
    bound = sum(Fraction(num, den) for den, num in negative.items())
    assert bound < 13
    print("Tail coefficient below 13. Remainder terms", len(rem))


if __name__ == "__main__":
    verify_region(Path(__file__).resolve().parent.parent)
    det = determinant()
    print("Determinant terms", len(det))
    reduced = reduce_cubic(det)
    verify_remainder(reduced)
