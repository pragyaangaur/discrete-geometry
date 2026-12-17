"""Exact certificate for six lengths and a factor-six box of weights."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod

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


@lru_cache(None)
def sym(S):
    D = set()
    for p in permutations(E):
        U = perm(S, p)
        if any(switch(U, a) == S for a in product([1, -1], repeat=6)):
            D.add(p)
    return D


def upper(W, w):
    e = sum(w[i] * w[j] * w[k] for i, j, k in T)
    N = gram(W, w)
    hi = e * 10000
    lo = 0

    # Translate the characteristic polynomial from X to X+h
    # during bisection. Independently recompute it at the final h.
    a0,a1,a2,a3,a4,a5,a6 = char([[-10000*x for x in row] for row in N])

    def ok(h):
        return variation((
            a0,
            6*h+a1,
            (15*h+5*a1)*h+a2,
            ((20*h+10*a1)*h+4*a2)*h+a3,
            (((15*h+10*a1)*h+6*a2)*h+3*a3)*h+a4,
            ((((6*h+5*a1)*h+4*a2)*h+3*a3)*h+2*a4)*h+a5,
            (((((h+a1)*h+a2)*h+a3)*h+a4)*h+a5)*h+a6
        )) <= 2

    while hi - lo > 1:
        a = (lo + hi) // 2
        if ok(a):
            hi = a
        else:
            lo = a
    assert variation(char([[hi*(i==j)-10000*N[i][j] for j in E] for i in E])) <= 2
    return hi


V = tuple(product([0, 1], repeat=6))
B = tuple(sum(3**j * x for j, x in enumerate(h)) for h in V)


def run(S, J, l=1, r=6):
    W = table([0 if i in J else s for i, s in enumerate(S)])

    @lru_cache(None)
    def value(w):
        N = prod(w)
        e = sum(w[i] * w[j] * w[k] for i, j, k in T)
        return upper(W, w), e * 10000, sum(w), sum(N // i for i in w)

    D = Counter()

    def box(L, R, h):
        D[h] += 1
        Z = []
        for x in V:
            w = tuple(R[i] if x[i] else L[i] for i in E)
            u, e, g, f = value(w)
            if u * (e - u) < g * f * 10**8:
                print("corner",w,h,flush=True)
                return False
            Z.append((u, e, g, f))
        out = [0] * 729
        for i, (u, e, g, f) in zip(B, Z):
            for j, (v, _, b, a) in zip(B, Z):
                out[i + j] += v * (e - u) - g * a * 10**8
        if min(out) >= 0:
            return True
        if h >= 30:
            print("depth",L,R,flush=True)
            return False
        k = max(E, key=lambda i: R[i] * (prod(L) // L[i]))
        m = (L[k] + R[k]) // 2
        assert L[k] < m < R[k]
        return box(L, R[:k] + (m,) + R[k + 1 :], h + 1) and box(
            L[:k] + (m,) + L[k + 1 :], R, h + 1
        )

    ans = box((l * 32,) * 6, (r * 32,) * 6, 0)
    return ans, D, value.cache_info().misses


def canon(S, J):
    return min(
        tuple(sorted(T.index(tuple(sorted(p[i] for i in T[j]))) for j in J))
        for p in sym(S)
    )


def verify():
    cover()
    for cls, S in enumerate(reps[1:], 1):
        # Only the indicated orbits are needed. An omitted test implies no converse.
        sizes = [1,2] if cls < 2 else [2,3]
        skip = {1: {(3,)}, 2: {(1,7),(5,7)}, 3: {(0,3),(0,1),(1,2)}}[cls]
        need = set()
        for size in sizes:
            for J in combinations(range(20), size):
                if size==3 and any(canon(S,I) in need for I in combinations(J,2)):
                    continue
                if size==2 and any(canon(S,(i,)) in need for i in J):
                    continue
                if canon(S,J) not in skip:
                    need.add(canon(S,J))
        count = nodes = 0
        for J in sorted(need):
            ok, D, n = run(S, J)
            print(cls,J,ok,n,flush=True)
            assert ok, (cls,J)
            nodes += sum(D.values())
            count += n
        print(
            "class, symmetries, orbits, nodes, evaluations",
            cls,
            len(sym(S)),
            len(need),
            nodes,
            count,
            flush=True,
        )
        # Every triple of deletions must contain a certified subset.
        assert all(
            any(canon(S, I) in need for size in sizes for I in combinations(J, size))
            for J in combinations(range(20), 3)
        )
        K = [
            J
            for size in sizes
            for J in combinations(range(20), size)
            if not any(canon(S, I) in need for k in sizes for I in combinations(J, k))
        ]
        if cls >= 2:
            K.extend((i,) for i in range(20) if all(i not in J for J in K))
        if not K:
            K = [()]
        adj = pathmasks()
        seen = set()
        for p in permutations(E):
            L = perm(S, p)
            inds = tuple(T.index(tuple(sorted(p[q] for q in t))) for t in T)
            ks = tuple(
                sorted(sum((i in j) << q for q, i in enumerate(inds)) for j in K)
            )
            quick = [q for q in adj if all(not q & k for k in ks)]
            for a in product([1, -1], repeat=5):
                mask = sum((x < 0) << i for i, x in enumerate(switch(L, (1,) + a)))
                if any(mask & q and ~mask & q for q in quick):
                    continue
                if (mask, ks) in seen:
                    continue
                assert success(mask, ks), (cls, p, a)
                seen.add((mask, ks))
        print(
            "exception sets, distinct second-stage tests", len(K), len(seen), flush=True
        )


if __name__ == "__main__":
    verify()
