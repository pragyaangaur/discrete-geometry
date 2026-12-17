"""Polynomial verification in the 33 independent normal-form entries."""

from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions.")


class Polynomial(Counter):
    # Five bits per variable. All exponents are below 32.
    def __add__(self, other):
        result = Polynomial(self)
        result.update(other)
        return result

    def __sub__(self, other):
        result = Polynomial(self)
        result.subtract(other)
        return result

    def __mul__(self, other):
        if isinstance(other, int):
            return Polynomial({k: v * other for k, v in self.items()})
        result = Polynomial()
        for i, a in self.items():
            for j, b in other.items():
                result[i + j] += a * b
        return result

    __rmul__ = __mul__

    def square(self):
        return self * self

    def half(self):
        assert all(v % 2 == 0 for v in self.values())
        return Polynomial({k: v // 2 for k, v in self.items()})


def multiply(left, right, exterior=False):
    result = {}
    for a, f in left.items():
        for b, g in right.items():
            if exterior and a & b:
                continue
            inversions = sum(i > j for i in a for j in b)
            sign = (-1) ** (inversions + len(a & b))
            t = a ^ b
            result[t] = result.get(t, Polynomial()) + sign * (f * g)
    return result


def contract(form, i):
    return {
        t - {i}: (-1) ** sum(j < i for j in t) * v for t, v in form.items() if i in t
    }


def inner(left, right):
    return sum((left[t] * right[t] for t in left.keys() & right.keys()), Polynomial())


def half_square(form):
    q = multiply(form, form)
    assert not any((q.pop(frozenset()) - inner(form, form)).values())
    assert all(len(t) == 4 or not any(v.values()) for t, v in q.items())
    return {t: v.half() for t, v in q.items() if any(v.values())}


def verify_normal():
    xyz = range(3)
    tail = range(3, 8)
    indices = range(8)
    a, h, kappa, *variables = [Polynomial({1 << (5 * i): 1}) for i in range(33)]
    A = {
        frozenset((i, j, k)): variables.pop()
        for i in xyz
        for j, k in combinations(tail, 2)
    }
    assert not variables
    B = {frozenset((3, 4, 5)): h, frozenset((3, 6, 7)): kappa}
    F = {**A, **B, frozenset(xyz): a}
    U, N = a.square(), inner(F, F)
    Q, R = half_square(F), half_square(A)
    P = multiply({frozenset(xyz): Polynomial({0: 1})}, A)
    left, right = multiply(A, B), multiply(B, A)
    C = {t: (left[t] + right[t]).half() for t in left}
    c2 = inner(C, C)
    links = [contract(F, i) for i in indices]
    m2 = sum((inner(x, y).square() for x, y in product(links, repeat=2)), Polynomial())
    d6 = 3 * N.square() - m2 + 2 * inner(Q, Q)
    alpha = [contract(A, i) for i in xyz]

    def add(*args):
        return {
            i: sum((p[i] for p in args if i in p), Polynomial())
            for i in set().union(*args)
        }

    def scale(q, p):
        return {i: q * x for i, x in p.items()}

    def norm(p):
        return inner(p, p)

    def eq(x, y):
        assert not any((x - y).values())

    def b9(p):
        z = [contract(p, i) for i in indices]
        return sum(
            (
                norm(multiply(multiply(x, y, True), p, True))
                for x, y in product(z, repeat=2)
            ),
            Polynomial(),
        )

    W = [[multiply(x, y, True) for y in alpha] for x in alpha]
    T = add(*(W[i][i] for i in xyz))
    w2 = sum((norm(w) for row in W for w in row), Polynomial())
    Z = sum((norm(multiply(x, B, True)) for x in alpha), Polynomial())
    L = half_square(B)
    M = add(R, L)
    eq(
        b9(F),
        b9(add(A, B)) + 9 * U * (w2 + 4 * norm(L) + 2 * c2 + 4 * Z + 4 * inner(T, L)),
    )
    unit = {frozenset(): U}
    six_delta = U * (d6 - 6 * U * (N - U)) - 2 * inner(Q, multiply(Q, Q))
    rhs = (
        U * (3 * (w2 - norm(T)) + 12 * norm(L) + 6 * Z + 6 * inner(T, L))
        - 2 * inner(add(scale(3, unit), scale(3 * a, P), M), multiply(M, M))
        + 6 * inner(add(unit, scale(-1 * a, P), scale(-1, M)), multiply(C, C))
    )
    eq(six_delta, rhs)
    # Entries in lexicographic order on the five complementary axes.
    sos = Polynomial()
    for x in alpha:
        p, q, r, s, t, u, v, w, y, z = (x[frozenset(t)] for t in combinations(tail, 2))
        sos = (
            sos
            + 2 * (h * z - kappa * t).square()
            + (h * y + kappa * u).square()
            + (kappa * y + h * u).square()
            + (h * w - kappa * v).square()
            + (kappa * w - h * v).square()
            + h.square() * (s.square() + r.square())
            + kappa.square() * (q.square() + p.square())
        )
    eq(sos, 2 * Z + c2 + 4 * inner(T, L))
    print(
        "Trace, tensor and square identities verified.",
        sum(bool(v) for v in six_delta.values()),
    )


if __name__ == "__main__":
    verify_normal()
