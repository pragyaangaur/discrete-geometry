"""Cross-check the disks, signed mixtures and exact polynomial coefficients."""

import gzip
import json
from collections import defaultdict
from functools import cache
from itertools import combinations as comb
from itertools import product
from math import prod
from pathlib import Path

from flint import fmpq_mpoly_ctx

import verify as v


@cache
def ears(V):
    if len(V) == 3:
        return {frozenset([V])}
    return {
        p | {tuple(sorted((V[i - 1], x, V[(i + 1) % len(V)])))}
        for i, x in enumerate(V)
        for p in ears(V[:i] + V[i + 1 :])
    }


def det(t):
    return (-1) ** sum(i > j for i, j in comb(t, 2))


def disk(faces):
    d = defaultdict(int)
    for f in faces:
        for a in product(*(range(i) for i in f)):
            if len(set(a)) == 3:
                d[tuple(sorted(a))] += det(a)
    return {t for f in faces for t in comb(f, 2)}, d


def coverage():
    rows = list(map(disk, ears(tuple(range(9)))))
    assert len(rows) == 429
    out = set()
    n = 0
    for (u, a), (w, b) in comb(rows, 2):
        if len(u & w) != 9 or min(sum(i in e for e in u | w) for i in range(9)) < 4:
            continue
        n += 1
        out.add(
            min(
                "".join(str(1 + s * (a[t] - b[t])) for t in order)
                for s in (-1, 1)
                for order in (
                    v.triples,
                    [tuple(sorted(7 - i for i in p)) for p in v.triples],
                )
            )
        )
    assert n == 1308
    return out


def binary(code):
    steps = code[:8]
    ans = defaultdict(int)
    it = iter(code[8:])

    def node(i, j):
        if j - i < 3:
            return
        m, s, t = next(it), next(it), next(it)
        assert i < m < j and max(abs(s), abs(t)) <= 1 and s * t >= 0
        for a, b, c in comb(range(i, j), 3):
            if a < m <= c:
                p = [steps[h] for h in (a, b, c)]
                k = tuple(abs(x) - 1 for x in p)
                ans[tuple(sorted(k))] = (
                    det(k) * (s if b < m else t) * (-1 if prod(p) < 0 else 1)
                )
        node(i, m)
        node(m, j)

    node(0, 8)
    return ans


I = range(8)
ctx = fmpq_mpoly_ctx.get(tuple("abcdefgh"))
w = ctx.gens()


def inner(a, b):
    return sum((a[x] * b[x] for x in a.keys() & b.keys()), 0 * w[0])


@cache
def blade(a, b):
    k = list(a)
    s = 1
    for i in b:
        s *= (-1) ** sum(j > i for j in k)
        if i in k:
            k.remove(i)
            s *= -1
        else:
            k.append(i)
            k.sort()
    return tuple(k), s


def mul(a, b, wedge=False, targets=None):
    q = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items():
            k, s = blade(i, j)
            if wedge and len(k) < len(i) + len(j):
                continue
            if targets is not None and k not in targets:
                continue
            q[k] += s * x * y
    return {k: x for k, x in q.items() if x}


def e(k):
    return sum(prod(a) ** 2 for a in comb(w, k))


E, B, C = e(3), e(1) * e(5), e(1) ** 2 * e(7)


def polynomial(d, mode):
    F = {k: x * prod(w[i] for i in k) for k, x in d.items() if x}
    L = [
        {
            tuple(j for j in k if i != j): (-1) ** k.index(i) * x
            for k, x in F.items()
            if i in k
        }
        for i in I
    ]
    N = inner(F, F)
    Q = {k: x / 2 for k, x in mul(F, F).items() if k}
    D = (
        3 * N * N
        - sum(inner(a, b) ** 2 for a, b in product(L, repeat=2))
        + 2 * inner(Q, Q)
    ) / 6
    J = inner(mul(Q, Q, targets=Q), Q) / 3
    for i, j in comb(range(9), 2):
        b = mul(mul(L[i], L[j - 1], True), F, True)
        J += 11 * (1 if i == j - 1 else 2) * inner(b, b) / 108
    p = D + E * (E - N) - B
    pos = ctx.from_dict({k: x for k, x in p.terms() if x > 0})
    z = 24 * (E * p + C - (E - N) * B - J)
    return 11 * z - 48 * E * pos if mode == 1 else 9 * E * z - 264 * B * pos


with gzip.open(Path(__file__).with_name("certificates.json.gz")) as stream:
    data = json.load(stream)
assert data.keys() == coverage()
for i, (x, (kind, *args)) in enumerate(data.items()):
    d = dict(zip(v.triples, [int(a) - 1 for a in x]))
    if kind == "mix":
        a = defaultdict(int)
        for weight, code in args[0]:
            for key, val in binary(code).items():
                a[key] += weight * val
        assert all(d[k] * sum(t[0] for t in args[0]) == a[k] for k in d)
    else:
        m = 1 if kind == 1 else 2
        assert polynomial(d, m) == ctx.from_dict(
            {tuple(int(h) * 2 for h in k): int(b) for k, b in v.test(x, m).terms()}
        ), x
    if i % 100 == 0:
        print(i, flush=True)
print("Ear coverage, mixtures and all exact polynomials agree")
