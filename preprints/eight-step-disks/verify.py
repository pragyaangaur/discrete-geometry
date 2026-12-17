import gzip
import json
from itertools import combinations, product
from math import prod
from pathlib import Path

from flint import fmpz_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions")
I = range(8)
triples = list(combinations(I, 3))


def blade(indices):
    return sum(1 << i for i in indices)


def sign(i, j):
    return (-1) ** sum((j & ((1 << k) - 1)).bit_count() for k in I if i >> k & 1)


def strip(A, i):
    bit = 1 << i
    return {j ^ bit: sign(bit, j) * x for j, x in A.items() if j & bit}


def scalar(A, B, metric):
    return sum(x * B[i] * metric[i] for i, x in A.items() if i in B)


def mul(A, B, metric=None):
    out = {}
    for i, x in A.items():
        for j, y in B.items():
            if metric is None and i & j:
                continue
            v = sign(i, j) * x * y
            if i & j:
                v *= (-1) ** ((i & j).bit_count()) * metric[i & j]
            out[i ^ j] = out.get(i ^ j, 0) + v
    return {i: x for i, x in out.items() if x}


def exact(x, k):
    y = x // k
    assert y * k == x
    return y


def invariants(A, w):
    metric = [prod(w[i] for i in I if b >> i & 1) for b in range(256)]
    sq = mul(A, A, metric)
    N = sq.pop(0)
    assert N == scalar(A, A, metric)
    assert all(i.bit_count() == 4 for i in sq)
    Q = {i: exact(v, 2) for i, v in sq.items()}
    links = [strip(A, i) for i in I]
    # Coordinate contractions omit sqrt(w_i), restored in the trace.
    tr = sum(
        w[i] * w[j] * scalar(links[i], links[j], metric) ** 2
        for i, j in product(I, repeat=2)
    )
    D = exact(3 * N * N - tr + 2 * scalar(Q, Q, metric), 6)
    cube = mul(mul(Q, Q, metric), Q, metric).get(0, 0)
    norm = sum(
        w[i] * w[j] * metric[t] * value**2
        for i, j in product(I, repeat=2)
        for t, value in mul(mul(links[i], links[j]), A).items()
    )
    return N, D, cube, norm


ctx = fmpz_mpoly_ctx.get(tuple("abcdefgh"))
w = ctx.gens()


def elem(k):
    return sum(prod(z) for z in combinations(w, k))


E = elem(3)
B = elem(1) * elem(5)
C = elem(1) ** 2 * elem(7)


def test(word, mode):
    assert len(word) == 56 and set(word) <= set("012") and mode in (1, 2)
    A = {blade(u): int(digit) - 1 for u, digit in zip(triples, word) if digit != "1"}
    N, D, cube, norm = invariants(A, w)
    missing = E - N
    p = D + E * missing - B
    pos = ctx.from_dict({k: v for k, v in p.terms() if v > 0})
    Z = 24 * (E * p + C - missing * B) - 8 * cube - exact(22 * norm, 9)
    return 11 * Z - 48 * E * pos if mode == 1 else 9 * E * Z - 264 * B * pos


def squares(P):
    coeff = {k: int(v) for k, v in P.terms()}
    count = 0
    for k in sorted(
        (k for k, v in coeff.items() if v < 0), key=lambda k: (coeff[k], k[::-1])
    ):
        while coeff[k] < 0:
            best = 0
            for j in I:
                for i in range(j):
                    if not k[i] or not k[j]:
                        continue
                    x, y = (
                        tuple(m + s * ((r == i) - (r == j)) for r, m in enumerate(k))
                        for s in (1, -1)
                    )
                    cap = min(coeff.get(x, 0), coeff.get(y, 0))
                    if cap > best:
                        best, l, r = cap, x, y
            assert best > 0
            n = min(best, (1 - coeff[k]) // 2)
            coeff[k] += 2 * n
            coeff[l] -= n
            coeff[r] -= n
            count += 1
    assert min(coeff.values()) >= 0
    return count


def mixture(word, rows):
    """Evaluate each triple at the first split separating its positions."""
    totals = [0] * 56
    mass = 0
    for weight, code in rows:
        assert type(weight) is int and weight > 0 and len(code) in (29,)
        assert all(type(x) is int for x in code)
        mass += weight
        order = code[:8]
        assert sorted(map(abs, order)) == list(range(1, 9))
        cursor = 8
        splits = []

        def visit(lo, hi, code=code, splits=splits):
            nonlocal cursor
            if hi - lo <= 2:
                return
            mid, s, t = code[cursor : cursor + 3]
            assert lo < mid < hi and abs(s) <= 1 and abs(t) <= 1 and s * t >= 0
            splits.append((lo, mid, hi, s, t))
            cursor += 3
            visit(lo, mid)
            visit(mid, hi)

        if len(code) > 8:
            visit(0, 8)
        assert not any(code[cursor:])
        positions = {abs(v): j for j, v in enumerate(order)}
        for slot, triple in enumerate(combinations(range(1, 9), 3)):
            ids = [positions[u] for u in triple]
            value = (-1) ** sum(a > b for a, b in combinations(ids, 2)) * prod(
                1 if order[j] > 0 else -1 for j in ids
            )
            if splits:
                i, j, k = sorted(ids)
                value *= next(
                    s if j < m else t
                    for lo, m, hi, s, t in splits
                    if lo <= i < m <= k < hi
                )
            totals[slot] += weight * value
    assert mass > 0 and totals == [mass * (int(d) - 1) for d in word]


def triangulations(a, c):
    if c == a + 1:
        yield []
    for b in range(a + 1, c):
        for left in triangulations(a, b):
            for right in triangulations(b, c):
                yield [(a, b, c)] + left + right


def representatives():
    disks = []
    for faces in triangulations(0, 8):
        edges = {t for f in faces for t in combinations(f, 2) if 1 < t[1] - t[0] < 8}
        assert len(edges) == 6
        values = [
            sum(i < a <= j < b <= k < c for a, b, c in faces) for i, j, k in triples
        ]
        assert set(values) <= {0, 1}
        disks.append((edges, values))
    assert len(disks) == 429
    reverse = [triples.index((7 - k, 7 - j, 7 - i)) for i, j, k in triples]
    words = set()
    count = 0
    for (l, x), (r, y) in combinations(disks, 2):
        if l & r:
            continue
        if any(sum(i in t for t in l | r) < 2 for i in range(9)):
            continue
        count += 1
        s = "".join(str(1 + a - b) for a, b in zip(x, y))
        t = "".join(s[i] for i in reverse)
        flip = str.maketrans("02", "20")
        words.add(min(s, t, s.translate(flip), t.translate(flip)))
    print("Unordered pairs and representatives", count, len(words), flush=True)
    return words


def mean(poly, groups):
    coeff = {k: 5 * int(v) for k, v in poly.terms()}
    for key, rows in groups.items():
        k = tuple(map(int, key))
        moment = [0] * 8
        for u, n in rows:
            assert type(n) is int and n > 0 and len(u) == len(key) == 8
            t = tuple(map(int, u))
            coeff[t] -= n
            coeff[k] += n
            for i in I:
                moment[i] += n * (t[i] - k[i])
        assert not any(moment)
    assert min(coeff.values()) >= 0


if __name__ == "__main__":
    from collections import Counter

    from frame import verify_normal

    verify_normal()
    with gzip.open(Path(__file__).with_name("certificates.json.gz")) as stream:
        data = json.load(stream)
    assert representatives() == data.keys()
    counts = Counter()
    for word, (kind, *args) in data.items():
        counts[kind] += 1
        if kind == "mix":
            mixture(word, *args)
        elif kind == "mean":
            mean(test(word, 2), *args)
        else:
            assert kind in (1, 2) and not args
            squares(test(word, kind))
    print("Verified", counts)
