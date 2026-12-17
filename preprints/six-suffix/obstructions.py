"""Exact failures of the separate sufficient tests, not of the comass conjecture."""

from itertools import combinations
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
words = Path(__file__).with_name("remaining.txt").read_text().split()
# A zero denotes 1/1000. The second entry is lambda before rescaling.
tests = [
    ([10, 1, 1, 1, 1, 0], 18, [3, 4, 5]),
    ([0, 1, 1, 3, 3, 0], 5, []),
    ([0, 1, 1, 0, 3, 3], 5, []),
    ([1, 1, 0, 0, 3, 3], 5, []),
    ([10, 0, 1, 1, 1, 1], 18, [1, 2, 3]),
    ([1, 1, 0, 3, 3, 0], 5, []),
    ([10, 0, 1, 1, 1, 1], 18, [1, 4, 5]),
    ([3, 3, 10, 1, 3, 0], 31, []),
    ([3, 3, 1, 3, 10, 0], 31, []),
]


def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum(
        (-1) ** i * v * det([r[:i] + r[i + 1 :] for r in A[1:]])
        for i, v in enumerate(A[0])
        if v
    )


R = range(6)
for index, (word, (pattern, value, indices)) in enumerate(
    list(zip(words, tests, strict=True))
    + [(words[-1], ([10, 106, 59, 43, 43, 0], 4380, []))],
    1,
):
    y = [1000 * v or 1 for v in pattern]
    if index == 10:
        y[-1] = 7
    x = value * 10**6
    m = sum(y)

    def s(j):
        return sum(map(prod, combinations(y, j)))

    H = m * x**2 - s(3) * x + s(5)
    Z = x**3 - s(2) * x**2 + s(4) * x - s(6)
    Q = x * H - m * Z
    assert H > 0 and 2 * m * x > s(3) and Q > 0
    F = dict(zip(combinations(range(8), 3), [1 - int(c) for c in word], strict=True))
    assert all(F[0, 1, i + 2] == 1 for i in R)
    assert all(F[0, i + 2, j + 2] == F[1, i + 2, j + 2] for i, j in combinations(R, 2))

    def link(i, t):
        if i in t:
            return 0
        a = tuple(k + 2 for k in sorted((i,) + t))
        return (-1) ** sum(j < i for j in t) * F[(0,) + a if len(t) == 1 else a]

    def gram(i, j, k):
        return sum(
            prod(y[h] for h in t) * link(i, t) * link(j, t) for t in combinations(R, k)
        )

    u = [sum(y[j] * link(i, (j,)) for j in R) for i in R]
    L = prod(y)
    if indices:
        a, b = {1: (3, 4), 5: (6, 7), 7: (4, 5)}[index]

        def coeff(i, j, k):
            t = i, j, k
            return (-1) ** sum(a > b for a, b in combinations(t, 2)) * F[
                tuple(sorted(t))
            ]

        outside = sorted(set(range(8)) - {a, b})
        assert all(
            coeff(a, i, j) == coeff(b, i, j) for i, j in combinations(outside, 2)
        )
        assert [i for i in outside if not coeff(a, b, i)] == [i + 2 for i in indices]
    for r in [6518] if index == 10 else sorted({0, sum(y[i] for i in indices)}):
        M = [
            [
                Q
                * (
                    (L // y[i] * (m + r) * x if i == j else 0)
                    - L * (r * gram(i, j, 1) + gram(i, j, 2))
                )
                - L * (x * H + r * Z) * u[i] * u[j]
                for j in R
            ]
            for i in R
        ]
        d = det(
            [
                [M[i][j] - M[5][j] - M[i][5] + M[5][5] for j in range(5)]
                for i in range(5)
            ]
        )
        print("word", min(index, 9), "r", r, "negative determinant", d < 0)
        if index == 10:
            ph = x * H + r * Z
            assert 0 < 4 * ph < r * r * H and Z < 0
        assert d < 0
