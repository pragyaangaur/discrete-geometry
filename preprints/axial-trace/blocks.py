"""Verify the adapted-frame identities in the 33-variable polynomial ring."""

from itertools import combinations
import axis
from frame import Polynomial, multiply, contract, half_square, inner


def check():
    top = range(3)
    tail = range(3, 8)
    K = frozenset(top)
    a, h, k, *variables = [Polynomial({1 << (5 * i): 1}) for i in range(33)]
    A = {
        frozenset((i, j, l)): variables.pop()
        for i in top
        for j, l in combinations(tail, 2)
    }
    B = {frozenset((3, 4, 5)): h, frozenset((3, 6, 7)): k}
    F = {**A, **B, K: a}

    def add(*forms):
        return {
            t: sum((f[t] for f in forms if t in f), Polynomial())
            for t in set().union(*forms)
        }

    def scale(x, f):
        return {t: x * v for t, v in f.items()}

    def equal(f, g):
        assert not any(any(p.values()) for p in add(f, scale(-1, g)).values())

    def project(f):
        return {t - K: v for t, v in f.items() if t >= K}

    def wedge(f, g):
        return multiply(f, g, True)

    def trace3(f, indices):
        return add(*(wedge(wedge(contract(f, i), contract(f, i)), f) for i in indices))

    R = half_square(A)
    J = {t: v for t, v in R.items() if t & K}
    L = half_square(B)
    P = multiply({K: Polynomial({0: 1})}, A)
    H = add(half_square(F), scale(-1 * a, P), scale(-1, R), scale(-1, L))
    W = [wedge(contract(A, i), contract(A, i)) for i in top]
    T = add(*W)
    equal(scale(2, add(R, scale(-1, J))), scale(-1, T))
    n3 = project(trace3(A, tail))
    PJ = {t: v for t, v in multiply(P, J).items() if len(t) == 4 and not t & K}
    equal(scale(-2, PJ), n3)
    tr = trace3(F, range(8))
    equal(project(tr), add(scale(3 * a, T), n3, scale(-2 * a, L)))
    other = {t: v for t, v in tr.items() if not t >= K}
    equal(other, scale(-2, add(scale(a, wedge(P, B)), wedge(J, B), wedge(H, A))))
    for i in top:
        d = trace3(F, [i])
        z = wedge(contract(A, i), B)
        assert not any(
            (
                inner(d, d) - a.square() * (9 * inner(W[i], W[i]) + 4 * inner(z, z))
            ).values()
        )
    print("All block identities agree.")


if __name__ == "__main__":
    check()
