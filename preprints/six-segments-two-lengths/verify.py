"""Integer certificate for six edges with two groups of three equal weights."""

from itertools import combinations, product, permutations
from math import comb
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")
E = range(6)
T = list(combinations(E, 3))


def val(S, i, j, k):
    if i == j or i == k or j == k:
        return 0
    return S[T.index(tuple(sorted((i, j, k))))] * (-1) ** ((i > j) + (i > k) + (j > k))


def valid(S):
    for i in E:
        f = lambda j, k: val(S, i, j, k)
        for a, b, c, d in combinations([j for j in E if j != i], 4):
            if f(a, b) * f(c, d) == -f(a, c) * f(b, d) == f(a, d) * f(b, c):
                return False
    return True


# Coefficients of det(X I + B) by Newton identities
def char(B):
    C = B
    t = []
    p = [1]
    for j in range(1, 7):
        t.append(sum(C[i][i] for i in E))
        q = sum((-1) ** i * p[-i - 1] * x for i, x in enumerate(t))
        assert q % j == 0
        p.append(q // j)
        if j < 6:
            C = [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in C]
    return tuple(p)


pairs = list(combinations(E, 2))


def table(S):
    return [[val(S, i, p, q) for p, q in pairs] for i in E]


def gram(W, w):
    A = [[row[j] * w[p] * w[q] for j, (p, q) in enumerate(pairs)] for row in W]
    return [[w[i] * sum(a * b for a, b in zip(A[i], y)) for y in W] for i in E]


def adjacent(i, j):
    t = set(T[i])
    u = set(T[j])
    if len(t & u) != 2:
        return False
    a, b = sorted(t ^ u)
    return not any(a < k < b for k in t & u)


def pathmasks():
    A = [(1 << i | 1 << j) for i, j in combinations(range(20), 2) if adjacent(i, j)]
    return A


def perm(S, p):
    return tuple(val(S, p[i], p[j], p[k]) for i, j, k in T)


def switch(S, a):
    return tuple(s * a[i] * a[j] * a[k] for s, (i, j, k) in zip(S, T))


# Representatives and all their signed relabellings.
reps = [
    tuple(-1 if i in neg else 1 for i in range(20))
    for neg in [(), (19,), (18, 19), (13, 16, 17)]
]


def cover():
    full = {(1,) * 10 + t for t in product([1, -1], repeat=10) if valid((1,) * 10 + t)}
    assert len(full) == 62
    for S in reps:
        for p in permutations(E):
            A = perm(S, p)
            for a in product([1, -1], repeat=6):
                full.discard(switch(A, a))
    assert not full
    print("All 62 normalized lists covered")


def variation(seq):
    nz = [s > 0 for s in seq if s]
    return sum(a != b for a, b in zip(nz, nz[1:]))


base = 1 << 128


def evaluate(W, H, x):
    a, b = (1 + 3 * x) * (1 + 2 * x), 1 + x
    y = (a + b) * (a * a + 5 * a * b + b * b + (1 + 3 * x) * (a + b))
    M = gram(W, [a if i in H else b for i in E])
    return char([[y * (i == j) - M[i][j] for j in E] for i in E])


def digits(v):
    L = []
    for j in range(37):
        d = (v + base // 2) % base - base // 2
        L.append(d)
        v = (v - d) // base
    assert v == 0
    return tuple(L)


def left(P):
    return tuple(
        tuple(sum(comb(36 - i, j - i) * a[i] for i in range(j + 1)) for j in range(37))
        for a in P
    )


def right(P):
    return tuple(row[::-1] for row in left(tuple(r[::-1] for r in P)))


def ok(P):
    V = {1: 0}
    for row in P[1:]:
        S = {1 if c > 0 else -1 for c in row if c}
        if S:
            V = {s: max(w + (t != s) for t, w in V.items()) for s in S}
    return max(V.values()) <= 2


def test(P, d=0):
    if ok(P):
        return d
    if d >= 17 or variation([sum(row) for row in P]) > 2:
        return 99
    return max(test(left(P), d + 1), test(right(P), d + 1))


@lru_cache(None)
def spectral(P, order):
    if test(P) != 99:
        return "global"
    if test(left(P)) == 99:
        return "unused"
    if order == 3:
        return "graph6"
    if test(left(right(P))) == 99 or test(left(right(right(P)))) == 99:
        return "unused"
    return "graph17"


def blocks(S, H, J):
    p = tuple(H) + tuple(i for i in E if i not in H)
    U = tuple(0 if i in J else s for i, s in enumerate(S))
    s = val(S, *H)

    def f(i, j, k):
        return val(U, p[i], p[j], p[k]) * s

    B = [f((i + 1) % 3, (i + 2) % 3, j + 3) for i in range(3) for j in range(3)]
    C = [f(i, (j + 1) % 3 + 3, (j + 2) % 3 + 3) for i in range(3) for j in range(3)]
    return tuple(B), tuple(C), f(3, 4, 5)


data = {}
counts = Counter()


def certify(H, S, J):
    from cert import check

    W = table([0 if i in J else s for i, s in enumerate(S)])
    P = tuple(map(digits, evaluate(W, H, base)))
    assert tuple(map(sum, P)) == evaluate(W, H, 1)
    method = spectral(P, len(J))
    counts[len(J), method] += 1
    if method.startswith("graph"):
        assert T.index(H) not in J
        assert check(*blocks(S, H, J), int(method[5:]), 10, 20)
    return method != "unused"


def prepare():
    for S in reps[1:]:
        for H in combinations(E, 3):
            for size in (1, 2):
                for J in combinations(range(20), size):
                    if size == 2 and any((H, S, (i,)) not in data for i in J):
                        continue
                    if not certify(H, S, J):
                        data[H, S, J] = True
            for J in combinations(range(20), 3):
                if all((H, S, p) in data for p in combinations(J, 2)):
                    assert certify(H, S, J)
    print(sorted(counts.items()), flush=True)


def getcliques(H, S):
    pairs = [frozenset(J) for J in combinations(range(20), 2) if (H, S, J) in data]
    return pairs + [
        frozenset([i])
        for i in range(20)
        if (H, S, (i,)) in data and not any(i in p for p in pairs)
    ]


def pathplan():
    def run(U):
        if len(U) < 3:
            yield ()
            return
        for i in [U[0], U[-1]]:
            r = tuple(x for x in U if i != x)
            for q in run(r):
                yield ((i, r),) + q

    def masks(k, p):
        return tuple(
            sum(1 << T.index(tuple(sorted((k, j, i)))) for i in t) for j, t in p
        )

    for outer in run(tuple(E)):
        yield [[masks(k, p) for p in run(r)] for k, r in outer[:-1]]


schemes = list(pathplan())


def success(mask, K):
    for scheme in schemes:
        U = {0}
        for row in scheme:
            V = set()
            for pp in row:
                good = 0
                for h, k in enumerate(K):
                    if any(m & mask & ~k and m & ~mask & ~k for m in pp):
                        good |= 1 << h
                if good + 1 == 1 << len(K):
                    return True
                V.add(good)
            U = {a | b for a in U for b in V}
            if (1 << len(K)) - 1 in U:
                return True
    return False


def probe():
    for j, S in enumerate(reps[1:], 1):
        for m in [3]:
            Hs = {H: getcliques(H, S) for H in combinations(E, m)}
            D = Counter()
            for p in permutations(E):
                inds = [T.index(tuple(sorted(p[q] for q in t))) for t in T]
                L = perm(S, p)
                masks = [
                    sum((x < 0) << i for i, x in enumerate(switch(L, (1,) + a)))
                    for a in product([1, -1], repeat=5)
                ]
                for H, cl in Hs.items():
                    cl = cl or [frozenset()]
                    K = [sum((b in c) << i for i, b in enumerate(inds)) for c in cl]
                    sing = 0
                    for k in K:
                        sing |= k
                    B = [q for q in pathmasks() if not q & sing]
                    for mask in masks:
                        if any(mask & q and ~mask & q for q in B):
                            continue
                        D["tested"] += 1
                        if not success(mask, K):
                            raise AssertionError((j, m, p, H, K, mask))
            print(
                "Path class, large weights, second-stage cases:",
                j,
                m,
                D["tested"],
                flush=True,
            )


if __name__ == "__main__":
    cover()
    prepare()
    probe()
    print("All checks passed")
