"""Integer certificate for six edges with two distinguished weights."""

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


base = 1 << 64


def evaluate(W, H, x):
    M = gram(W, [x if i in H else 1 for i in E])
    return char([[(4 + 10 * x + 4 * x * x) * (i == j) - M[i][j] for j in E] for i in E])


def digits(v):
    L = []
    for j in range(13):
        d = (v + base // 2) % base - base // 2
        L.append(d)
        v = (v - d) // base
    assert v == 0
    return tuple(L)


def left(P):
    return tuple(
        tuple(sum(comb(12 - i, j - i) * a[i] for i in range(j + 1)) for j in range(13))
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
def both(P):
    return test(left(P)), test(right(P))


data = {}


def spectral():
    counts = Counter()
    for S in reps[1:]:
        for size in (1, 2):
            for J in combinations(range(20), size):
                W = table([0 if i in J else a for i, a in enumerate(S)])
                for H in combinations(E, 2):
                    P = tuple(map(digits, evaluate(W, H, base)))
                    assert tuple(map(sum, P)) == evaluate(W, H, 1)
                    small, large = both(P)
                    for R, t in [(H, large), (tuple(sorted(set(E) - set(H))), small)]:
                        counts[t] += 1
                        if t == 99:
                            data[R, S, J] = True
    print("Depth histogram (99 means unused):", sorted(counts.items()))
    assert len(data) == 672


def getcliques(H, S):
    def ext(g, p):
        if not p:
            yield g
        for j, i in enumerate(p):
            yield from ext(g + [i], [k for k in p[j + 1 :] if (H, S, (i, k)) in data])

    L = list(ext([], [i for i in range(20) if (H, S, (i,)) in data]))
    return [frozenset(t) for t in L if not any(set(t) < set(q) for q in L)]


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
        for m in [2, 4]:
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


# Prune around three incident edges. Any uncovered tripod must have
# both special edges at its centre and the last sign type.
def branch_screen():
    count = 0
    for S in reps[1:]:
        for m in [2, 4]:
            for H in combinations(E, m):
                for K in getcliques(H, S):
                    for arms in combinations(E, 3):
                        if all(
                            any(T.index(tuple(sorted((a,) + r))) in K for a in arms)
                            for r in combinations(set(E) - set(arms), 2)
                        ):
                            assert S == reps[3] and m == 2 and set(H) <= set(arms)
                            count += 1
    assert count == 60
    print("Tripod exceptions:", count)


def plans(arms):
    def run(A):
        if sum(map(len, A)) < 3:
            yield ()
            return
        for i, t in enumerate(A):
            if not t:
                continue
            B = A[:i] + (t[:-1],) + A[i + 1 :]
            for q in run(B):
                yield ((t[-1], sum(B, ())),) + q

    def opts(k, t):
        B = tuple(tuple(i for i in row if i in t) for row in arms)
        return [tuple((k, j, r) for j, r in order) for order in run(B)]

    return [[opts(k, r) for k, r in q[:-1]] for q in run(arms)]


def examine():
    S = reps[3]
    for H in combinations(E, 2):
        K = getcliques(H, S)
        for p in permutations(sorted(set(E) - set(H))):
            for l in range(4):
                for b in range(4 - l):
                    A = ((H[0],) + p[:l], (H[1],) + p[l : l + b], p[l + b :])
                    arm = {i: j for j, t in enumerate(A) for i in t}
                    L = plans(A)

                    def pair(k, j, i):
                        return T.index(tuple(sorted((k, j, i))))

                    for a in product([1, -1], repeat=5):
                        a = (1,) + a

                        def group(k, j, r):
                            G = 0
                            for idx, C in enumerate(K):
                                v = [i for i in r if pair(k, j, i) not in C]
                                if any(
                                    (arm[i] == arm[y])
                                    != (
                                        a[i] * val(S, k, j, i) == a[y] * val(S, k, j, y)
                                    )
                                    for i, y in combinations(v, 2)
                                ):
                                    G |= 1 << idx
                            return G

                        f = lru_cache(None)(group)

                        def works():
                            for scheme in L:
                                V = {0}
                                for row in scheme:
                                    U = set()
                                    for plan in row:
                                        g = 0
                                        for x in plan:
                                            g |= f(*x)
                                        U.add(g)
                                    V = {x | y for x in V for y in U}
                                    if (1 << len(K)) - 1 in V:
                                        return True
                            return False

                        if not works():
                            raise AssertionError((S, H, K, A, a))
        print("Three-arm tree checks passed for", H, flush=True)


if __name__ == "__main__":
    cover()
    spectral()
    probe()
    branch_screen()
    examine()
    print("All checks passed")
