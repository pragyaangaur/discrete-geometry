"""Exact checks for seven spatial segments with one exceptional length.
Run python3 verify.py. All indices, including class numbers, start at zero.
"""

from math import comb
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Enable assertions")
E = range(7)
T = list(combinations(E, 3))


def val(S, i, j, k):
    if i == j or i == k or j == k:
        return 0
    return S[T.index(tuple(sorted((i, j, k))))] * (-1) ** ((i > j) + (i > k) + (j > k))


# Coefficients of det(X I + B) by Newton identities
def char(B):
    C = B
    t = []
    p = [1]
    for j in range(1, 8):
        t.append(sum(C[i][i] for i in E))
        q = sum((-1) ** i * p[-i - 1] * x for i, x in enumerate(t))
        assert q % j == 0
        p.append(q // j)
        if j < 7:
            C = [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in C]
    return tuple(p)


pairs = list(combinations(E, 2))


def table(S):
    return [[val(S, i, p, q) for p, q in pairs] for i in E]


def gram(W, w):
    A = [[row[j] * w[p] * w[q] for j, (p, q) in enumerate(pairs)] for row in W]
    return [[w[i] * sum(a * b for a, b in zip(A[i], y)) for y in W] for i in E]


def perm(S, p):
    return tuple(val(S, p[i], p[j], p[k]) for i, j, k in T)


def switch(S, a):
    return tuple(s * a[i] * a[j] * a[k] for s, (i, j, k) in zip(S, T))


def normalized():
    C = []
    for i in E:
        for a, b, c, d in combinations([j for j in E if j != i], 4):
            row = []
            for t in [(a, b), (c, d), (a, c), (b, d), (a, d), (b, c)]:
                u, v = t
                row.append(
                    (T.index(tuple(sorted((i, u, v)))), (-1) ** ((i > u) + (i > v)))
                )
            C.append((max(p for p, s in row), row))
    checks = [[r for q, r in C if q == k] for k in range(35)]

    def rec(S):
        if len(S) == 35:
            yield tuple(S)
            return
        for s in [-1, 1]:
            A = S + [s]
            for r in checks[len(S)]:
                a, b, c, d, e, f = [A[k] * z for k, z in r]
                if a * b == -c * d == e * f:
                    break
            else:
                yield from rec(A)

    yield from rec([1] * 15)


def classes():
    L = set(normalized())
    assert len(L) == 908
    R = []
    while L:
        S = min(L)
        R.append(S)
        for p in [list(range(1, 7)), list(range(6, 0, -1))]:
            for i in range(6):
                q = p[i:] + p[:i]
                U = perm(S, [0] + q)
                for a in [1, -1]:
                    A = switch(U, ([1 if p[0] == 1 else -1] + [a] * (6 - i) + [-a] * i))
                    assert A[:15] == (1,) * 15
                    L.discard(A)
    return R


def strip(row):
    # Divide out factors 47 + 110z - z^2, positive throughout the required tail.

    row = list(row)
    while any(row):
        v = row.copy()
        w = [0] * 29
        for i in range(28, 1, -1):
            k = -v[i]
            w[i - 2] = k
            v[i - 1] -= 110 * k
            v[i - 2] -= 47 * k
        if v[0] or v[1]:
            break
        row = w
    return row


def mat(S, J):
    W = table([s if i not in J else 0 for i, s in enumerate(S)])
    return tuple(gram(W, [x] + [1] * 6) for x in [0, 1])


def point(M, p, q):
    D = -(p**3) + 15 * p * p * q - 15 * p * q * q + q**3
    N = 6 * p**3 - 20 * p * p * q + 6 * p * q * q
    Y = p * (6 * D + N)
    A, B = M
    return char(
        [[Y * (i == j) - q * ((D - N) * A[i][j] + N * B[i][j]) for i in E] for j in E]
    )


def ok(P):
    # Largest possible variation for the two possible last nonzero signs.

    d = {1: 0}
    for row in P[1:]:
        u = {a for a, v in ((1, max(row)), (-1, -min(row))) if v > 0}
        if u:
            d = {s: max(v + (z != s) for z, v in d.items()) for s in u}
        if max(d.values()) > 2:
            return False
    return True


base = 1 << 256


def digits(x):
    L = []
    for _ in range(29):
        a = (x + base // 2) % base - base // 2
        L.append(a)
        x = (x - a) // base
    assert x == 0
    return tuple(L)


def half(row):
    return [sum(comb(28 - i, j - i) * row[i] for i in range(j + 1)) for j in range(29)]


def sub(P, d):
    if ok(P):
        return True
    if not d or not ok([[sum(r)] for r in P]):
        return False
    return sub([half(r) for r in P], d - 1) and sub([half(r[::-1]) for r in P], d - 1)


def test(S, J, l, r, q):
    # homogenous substitution p=l+rz, denominator q(1+z)

    M = mat(S, J)
    if not all(
        ok([[a] for a in point(M, p, q)]) for p in ((6, 10, 13) if r == 14 else (l, r))
    ):
        return False
    P = tuple(map(digits, point(M, l + r * base, q * (1 + base))))
    assert tuple(map(sum, P)) == point(M, l + r, q * 2)
    if r == 14:
        assert (l, q) == (6, 1)
        P = [strip(row) for row in P]
    return sub(P, 6)


def find(S, l, r, q):
    bad = {()}
    for d in range(1, 36):
        start = len(bad)
        if d == 1:
            L = list(combinations(range(35), 1))
        else:
            L = sorted(
                {
                    u + (i,)
                    for u in bad
                    if len(u) == d - 1
                    for i in range(u[-1] + 1, 35)
                    if all(k in bad for k in combinations(u + (i,), d - 1))
                }
            )
        for J in L:
            if not test(S, J, l, r, q):
                bad.add(J)
        if len(bad) == start:
            break
    return sorted(
        J
        for J in bad
        if not any(tuple(sorted(J + (i,))) in bad for i in range(35) if i not in J)
    )


ALL = (1 << 64) - 1


@lru_cache(None)
def orders(a, b):
    if b - a < 2:
        return [()]
    return [(a,) + t for t in orders(a + 1, b)] + [(b,) + t for t in orders(a, b - 1)]


@lru_cache(None)
def row(a, b, k):
    P = set()
    for rem in orders(a, b):
        U = list(range(a, b + 1))
        groups = []
        for j in rem:
            U.remove(j)
            groups.append(sum(1 << T.index(tuple(sorted((k, j, i)))) for i in U))
        P.add(tuple(groups))
    return sorted(P)


def plans():
    for rem in orders(0, 6):
        a, b = 0, 6
        scheme = []
        for k in rem[:-1]:
            if k == a:
                a += 1
            else:
                b -= 1
            scheme.append(row(a, b, k))
        yield scheme


Q = list(plans())
groups = sorted({m for plan in Q for opt in plan for seq in opt for m in seq})
pairs2 = sorted(
    {
        (i, j)
        for m in groups
        for i, j in combinations([i for i in range(35) if m >> i & 1], 2)
    }
)


def hit(mask, K):
    goal = (1 << len(K)) - 1

    @lru_cache(None)
    def val(m):
        a, b = m & mask, m & ~mask
        if not a or not b:
            return 0
        return sum(1 << i for i, k in enumerate(K) if a & ~k and b & ~k)

    @lru_cache(None)
    def vals(opt):
        R = set()
        for seq in opt:
            v = 0
            for m in seq:
                v |= val(m)
            if v == goal:
                return (goal,)
            R.add(v)
        return tuple(s for s in R if not any(t != s and t & s == s for t in R))

    for plan in Q:
        U = {0}
        for opt in plan:
            V = vals(tuple(opt))
            U = {u | v for u in U for v in V}
            if goal in U:
                return True
    return False


def path(S, K):
    bad = sum(1 << i for i in set().union(*K))
    changes = [sum((sum(a >> i & 1 for i in t) % 2) << a for a in range(64)) for t in T]
    directed = [
        [
            tuple(
                (
                    (ALL if val(S, i, j, k) < 0 else 0)
                    ^ changes[T.index(tuple(sorted((i, j, k))))]
                    if len({i, j, k}) == 3
                    else 0
                )
                for k in E
            )
            for j in E
        ]
        for i in E
    ]
    indices = {p: T.index(tuple(sorted(p))) for p in permutations(E, 3)}
    N = 0
    for p in permutations(E):
        if p[0] > p[6]:
            continue
        ix = [indices[p[i], p[j], p[k]] for i, j, k in T]
        signs = [directed[p[i]][p[j]][p[k]] for i, j, k in T]
        todo = ALL
        for i, j in pairs2:
            if not ((bad >> ix[i]) & 1 or (bad >> ix[j]) & 1):
                todo &= ~(signs[i] ^ signs[j])
                if not todo:
                    break
        if not todo:
            continue
        sets = [sum(1 << i for i, j in enumerate(ix) if j in k) for k in K]
        while todo:
            a = todo & -todo
            todo -= a
            N += 1
            mask = sum(1 << i for i, t in enumerate(signs) if t & a)
            if not hit(mask, sets):
                exceptional.append((p, mask))
    return N


def branch(K):
    for J in K:
        if len(J) < 6:
            continue
        for O in combinations(E, 4):
            if all(
                any(set(T[i]) & set(O) == set(p) for i in J) for p in combinations(O, 2)
            ):
                return J, O


def short(S, mixed):
    # Keep ordinary singletons which did not pass the test, checking every
    # pair among them.  For six classes also test mixed deletions.
    def passes(J):
        return test(S, J, 6, 7, 2)

    U = [i for i in range(15, 35) if not passes((i,))]
    assert all(passes(J) for J in combinations(U, 2))
    if mixed:
        K = [tuple(range(15))]
        for i in U:
            K.append((i,) + tuple(j for j in range(15) if not passes((i, j))))
        # All-special losses from a protected tripod.
        for O in combinations(range(1, 7), 4):
            J = tuple(T.index((0, a, b)) for a, b in combinations(O, 2))
            assert passes(J)
        assert all(len(j) < 6 for j in K[1:])
        return K
    # Apply path check with the exceptional edge ignored throughout.
    return [tuple(range(15)) + (i,) for i in U] or [tuple(range(15))]


def hull(S, p, mask, l, r, q):
    I = [T.index(tuple(sorted(p[i] for i in t))) for t in T]
    Z = [-1 if mask >> i & 1 else 1 for i in range(35)]
    V = range(1, 8)
    quad = {
        t: [
            T.index((i, j, k))
            for i in range(a, b)
            for j in range(b, c)
            for k in range(c, d)
        ]
        for t in combinations(V, 4)
        for a, b, c, d in (t,)
    }
    ambiguous = [t for t, v in quad.items() if len(set(Z[i] for i in v)) > 1]
    assert len(ambiguous) == 10
    outcomes = set()
    count = 0
    for s in product([-1, 1], repeat=len(ambiguous)):
        D = {t: Z[v[0]] for t, v in quad.items()}
        D.update(zip(ambiguous, s))
        faces = []
        for t in combinations(V, 3):
            u = set(
                D[tuple(sorted(t + (v,)))] * (-1) ** sum(i > v for i in t)
                for v in V
                if v not in t
            )
            if len(u) == 1:
                faces.append((t, -u.pop()))
        if any(
            sum(set(e) <= set(t) for t, f in faces) not in (0, 2)
            for e in combinations(V, 2)
        ):
            continue
        if len(faces) < 4:
            continue
        A = Z.copy()
        for i, t in enumerate(T):
            if min(t) > 0 and max(t) < 7:
                A[i] = 0
        for t, f in faces:
            if 1 not in t:
                for j in quad[(1,) + t]:
                    A[j] += f
        U = list(S)
        for i, j in enumerate(I):
            U[j] *= A[i] * Z[i]
        count += 1
        outcomes.add(tuple(U))
    assert count == 132 and len(outcomes) == 6
    assert all(test(U, (), l, r, q) for U in outcomes)


def check():
    R = classes()
    assert len(R) == 43 and R[0] == (1,) * 15 + (-1,) * 20
    for l, r, q in [(6, 7, 2), (7, 12, 2), (6, 14, 1)]:
        exceptional.clear()
        slow = 0
        sizes = Counter()
        for n, S in enumerate(R[1:], 1):
            if l == 6 and r == 7 and n not in [7, 16, 21, 24, 32, 36, 37, 41, 42]:
                K = short(S, n in [17, 20, 31, 35, 39, 40])
            else:
                K = find(S, l, r, q)
                assert branch(K) is None
                sizes.update(map(len, K))
            slow += path(S, K)
            if exceptional:
                assert (l, r, n) == (6, 7, 41)
                assert exceptional == [((2, 6, 4, 0, 1, 5, 3), 101187584)]
                hull(S, *exceptional[0], l, r, q)
                exceptional.clear()
                print("Six-edge hull checked")
        print(
            (l, r, q),
            "full path tests",
            slow,
            "maximal sets (full search)",
            sorted(sizes.items()),
            flush=True,
        )
    print("All checks passed.")


exceptional = []
if __name__ == "__main__":
    check()
