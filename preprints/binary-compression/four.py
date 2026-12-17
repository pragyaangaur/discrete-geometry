"""Exact verification of the two restricted determinants in Paper 148."""

from itertools import combinations, permutations
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions.")


class Polynomial(dict):
    """Packed exponents in base 32. All degrees below are at most 15."""

    def __add__(self, other):
        if isinstance(other, int):
            other = Polynomial({0: other})
        result = Polynomial(self)
        for k, n in other.items():
            result[k] = result.get(k, 0) + n
            if not result[k]:
                del result[k]
        return result

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            other = Polynomial({0: other})
        result = Polynomial()
        for i, a in self.items():
            for j, b in other.items():
                result[i + j] = result.get(i + j, 0) + a * b
        return Polynomial({i: a for i, a in result.items() if a})

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self


def parity(p):
    return (-1) ** sum(i > j for i, j in combinations(p, 2))


def alternating(t, values):
    if len(set(t)) < len(t):
        return 0
    return parity(t) * values[tuple(sorted(t))]


def determinant(rows):
    return sum(
        parity(p) * prod(row[j] for row, j in zip(rows, p))
        for p in permutations(range(len(rows)))
    )


I = range(4)
weights = [Polynomial({32**i: 1}) for i in I]
a, b, c, d = weights
m = sum(weights)
h = m - sum(prod(t) for t in combinations(weights, 3))
r = 1 - sum(prod(t) for t in combinations(weights, 2)) + a * b * c * d
Q = h - m * r
K = dict(zip(combinations(I, 2), (1, 1, 1, 0, 1, 1)))
T = dict(zip(combinations(I, 3), (-1, 0, 1, 1)))
u = [sum(weights[j] * alternating((j, i), K) for j in I) for i in I]


def restricted(form, degree, scale, charge):
    # Border by the constraint sum y_i = 0 and by the rank-one correction.
    # Multiply row i by w_i to clear the diagonal denominators.
    rows = []
    for i in I:
        entries = []
        for j in I:
            g = sum(
                prod(weights[k] for k in t)
                * alternating((i, *t), form)
                * alternating((j, *t), form)
                for t in combinations(I, degree - 1)
            )
            entries.append(scale * (i == j) - weights[i] * g)
        rows.append(entries + [weights[i] * u[i], weights[i]])
    rows.append([charge * x for x in u] + [Q, 0])
    rows.append([1] * 4 + [0, 0])
    return -1 * determinant(rows)


q = a * b + a * d + b * d
factor = c * (b + c) * h + a * d * (m * c * c * (q - 1) + (a + b + d) * q - a * b * d)
first = restricted(K, 2, 1, r)
second = restricted(T, 3, m, h)
assert first == b * c * (b + c) * (h + a * b * c + b * c * d) * (1 + a * a) * (
    1 + d * d
)
assert second == b * (h + a * b * d) * (m * m - a * b * c * d) * factor
print("Verified both determinants.", len(first), len(second))
