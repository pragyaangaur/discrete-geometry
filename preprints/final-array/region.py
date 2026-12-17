"""Verify the single square and the original localization for class 13005."""

from pathlib import Path

from itertools import combinations
import runpy
import sys


def verify_region(base, *, square_only=False):
    folder = base / "rank-two-defect"
    sys.path.insert(0, str(folder))
    lib = runpy.run_path(str(folder / "verify.py"))
    P = lib["Polynomial"]
    word = lib["last_word"]()
    assert word == "11112112212222220000000002220000000"
    verify_exterior(word)
    poly = lib["polynomial"](word, 4)
    a, b, c, d, e, f, g = [P({2 * k: 1}) for k in lib["units"]]
    s = c + d + e
    t = c * d + c * e + d * e
    q = c * d * e
    # Rank-two product from the two vectors checked by verify_exterior.
    X = lib["elementary"](7) * ((b+s+f+g)*(a+b+g) - (b+g).square())
    improved = poly + 72 * lib["E"] * X
    residual = improved - 9*a*f*f*g*g*g * (4*s*(b*f-t) + 3*q).square()
    assert all(v >= 0 for v in residual.values())
    positive = [v for v in residual.values() if v]
    assert len(positive) == 4351 and min(positive) == 72
    print("Single square verified. Positive coefficients:", len(positive))
    if square_only:
        return residual
    lower = (
        144
        * a
        * f
        * f
        * g
        * g
        * (
            (g + f) * (s * s * t * t - s * t * q)
            + g
            * (
                b * f * (s * q - 2 * s * s * t)
                + b * b * f * f * s * s
                + a * b * f * f * s * s
                + b * b * f * s * s * s
            )
        )
    )
    diff = poly - lower
    assert all(v >= 0 for v in diff.values())
    assert sum(v > 0 for v in diff.values()) == 4319
    print("Region bound verified.")


def wedge(A, B):
    ans = {}
    for i, x in A.items():
        for j, y in B.items():
            if set(i) & set(j):
                continue
            k = tuple(sorted(i + j))
            ans[k] = ans.get(k, 0) + x * y * (-1) ** sum(u > v for u in i for v in j)
    return ans


def contract(A, i):
    return {
        tuple(j for j in k if j != i): x * (-1) ** k.index(i)
        for k, x in A.items()
        if i in k
    }


def vec(x):
    return {(i,): v for i, v in enumerate(x)}


def verify_exterior(word):

    r = range(7)
    phi = dict(zip(combinations(r, 3), [int(x) - 1 for x in word]))
    X = [0, 1, 1, 1, 1, 1, 1]
    Z = [-1, 1, 0, 0, 0, 0, 1]
    A = {(2, 3): 1, (2, 4): -1, (3, 4): -1}
    R = vec([0, 0, 1, 1, 1, 0, 0])
    F = {(5,): 1}
    G = {(6,): 1}
    p = wedge(vec(X), A)
    q = wedge(vec(Z), wedge(R, F))
    h = wedge(vec(X), wedge(vec(Z), G))
    assert all(phi[k] == p.get(k, 0) - q.get(k, 0) + h.get(k, 0) for k in phi)
    for i in r:
        for j in r:
            assert wedge(wedge(contract(phi, i), contract(phi, j)), phi)[
                tuple(r)
            ] == -3 * (X[i] * Z[j] + Z[i] * X[j])
    print("exact exterior identities pass")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify_region(Path(__file__).resolve().parent.parent, square_only=True)
