"""Verify the reduction for all disjoint nonagon disk pairs."""

import gzip
import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

from verify import (
    B,
    C,
    E,
    I,
    blade,
    ctx,
    mean,
    mixture,
    squares,
    strip,
    test,
    triangulations,
    triples,
    w,
)

base = Path(__file__).parent
flip = str.maketrans("02", "20")


@cache
def reversal(n):
    ts = list(combinations(range(n), 3))
    return tuple(ts.index((n - 1 - k, n - 1 - j, n - 1 - i)) for i, j, k in ts)


def canon(x, n):
    y = "".join(x[i] for i in reversal(n))
    return min(x, y, x.translate(flip), y.translate(flip))


def graph(edges):
    nbr = [{j for j in range(9) if tuple(sorted((j, i))) in edges} for i in range(9)]
    colors = list(map(len, nbr))
    for _ in range(5):
        keys = [
            (colors[i], tuple(sorted(colors[j] for j in a))) for i, a in enumerate(nbr)
        ]
        colors = [sorted(set(keys)).index(k) for k in keys]
    groups = [[i for i, q in enumerate(colors) if q == h] for h in sorted(set(colors))]
    return min(
        "".join("1" if j in nbr[i] else "0" for i, j in combinations(sum(p, ()), 2))
        for p in product(*(permutations(g) for g in groups))
    )


def all_words():
    rows = []
    for faces in triangulations(0, 8):
        edges = {t for f in faces for t in combinations(f, 2) if 1 < t[1] - t[0] < 8}
        assert len(edges) == 6
        values = [
            sum(i < a <= j < b <= k < c for a, b, c in faces) for i, j, k in triples
        ]
        assert set(values) <= {0, 1}
        rows.append((edges, values))
    assert len(rows) == 429
    words = Counter()
    cycle = {(i, i + 1) for i in range(8)} | {(0, 8)}
    types = {}
    for (u, x), (v, y) in combinations(rows, 2):
        if u & v:
            continue
        key = canon("".join(str(1 + a - b) for a, b in zip(x, y)), 8)
        words[key] += 1
        edges = u | v | cycle
        deg = [sum(i in t for t in edges) for i in range(9)]
        info = (graph(edges), max(deg), deg.count(3), max(deg[0], deg[-1]))
        assert types.setdefault(key, info) == info
    assert sum(words.values()) == 23391 and len(words) == 11727
    return words, types


def faces(words):
    raw = set()
    for i in I:
        indices = [j for j, t in enumerate(triples) if i not in t]
        raw.update("".join(x[j] for j in indices) for x in words)
    return {canon(y, 7) for y in raw}


def boundary(data):
    direct = {x for x, (kind, *_) in data.items() if kind in (1, 2, "mix", "mean")}
    covered = faces(direct)
    remaining = faces(set(data) - direct) - covered
    print("Restrictions", len(covered), len(remaining))
    assert len(covered) == 3356 and len(remaining) == 7
    for y in remaining:
        if y == "1" * 35:
            continue
        it = iter(y)
        extended = "".join(next(it) if 7 not in t else "1" for t in triples)
        assert squares(test(extended, 1)) == 0


def tree(x, lo, hi):
    if hi - lo <= 2:
        return True
    for m in range(lo + 1, hi):
        left = {v for (i, j, k), v in zip(triples, x) if lo <= i < j < m <= k < hi}
        right = {v for (i, j, k), v in zip(triples, x) if lo <= i < m <= j < k < hi}
        if (
            len(left) <= 1
            and len(right) <= 1
            and not {"0", "2"} <= left | right
            and tree(x, lo, m)
            and tree(x, m, hi)
        ):
            return True
    return False


def ends(x):
    for b in (1, 2):
        if not tree(x, 0, b) or not tree(x, b + 3, 8):
            continue
        for a in (b, b + 1):
            c = 2 * b + 1 - a
            if all(
                v
                == (
                    "1"
                    if (j, k) == (a, a + 1)
                    and i < b
                    or (i, j) == (c, c + 1)
                    and k > b + 2
                    else "2"
                )
                for (i, j, k), v in zip(triples, x)
                if i < b + 3 and k >= b and (i, j, k) != (b, b + 1, b + 2)
            ):
                return True
    return False


def average(word, rows, use_ends, known):
    assert len(rows) in (1, 2)
    total = [0] * 56
    for weight, (source, perm, mask, neg) in rows:
        assert (
            weight == 1
            and sorted(perm) == list(I)
            and neg in (0, 1)
            and 0 <= mask < 256
        )
        assert len(source) == 56 and set(source) <= {"0", "1", "2"}
        if use_ends:
            assert ends(source)
        else:
            assert source in known
        for i, t in enumerate(triples):
            p = [perm[j] for j in t]
            exponent = (
                neg
                + sum((mask >> j) & 1 for j in t)
                + sum(a > b for a, b in combinations(p, 2))
            )
            total[i] += (-1) ** exponent * (
                int(source[triples.index(tuple(sorted(p)))]) - 1
            )
    assert total == [len(rows) * (int(v) - 1) for v in word]


def link(word, size):
    A = {blade(t): int(v) - 1 for t, v in zip(triples, word) if v != "1"}
    links = [strip(A, i) for i in I]
    for i, j in combinations(I, 2):
        outside = set(I) - {i, j}
        contrib = {k for k in outside if blade((j, k)) in links[i]}
        if len(contrib) > size:
            continue
        for s in (-1, 1):
            if all(
                links[i].get(blade(t), 0) == s * links[j].get(blade(t), 0)
                for t in combinations(outside, 2)
            ):
                return sorted(contrib), sorted(outside - contrib)
    raise AssertionError(word)


def charts(M, R):
    r = sum(w[j] for j in R)
    yield [3 * w[i] if i in R else w[i] + r if i in M else w[i] for i in I]
    for i in M:
        v = w[i] + 3
        vals = list(w)
        for j in R:
            vals[j] *= 8 * v
        vals[i] = 8 * r
        for j in M:
            if j != i:
                vals[j] += (3 * v * v - 8) * r
        yield vals


def derivative(word, j):
    """Lower bound at an interior maximum after clearing the arc cubic."""
    Q, V, T = (p.derivative(j) for p in (E, B, C))
    R = sum(
        w[a] * w[b]
        for a, b in combinations(I, 2)
        if j not in (a, b) and word[triples.index(tuple(sorted((a, b, j))))] == "1"
    )
    negative = ctx.from_dict({k: c for k, c in (Q - 2 * R).terms() if c < 0})
    positive = ctx.from_dict({k: c for k, c in (3 * R - 2 * Q).terms() if c > 0})
    return (
        81 * ((R * E - V) * E**2 + (T + (Q - 2 * R) * B) * E)
        + 18 * negative * B * E
        + (121 * (3 * R - 2 * Q) - 40 * positive) * C
    )


def limit(word, h, j):
    assert h in I and j in I and h != j
    p = test(word, 2)
    other = sum(w) - w[h]
    pieces = [{} for _ in range(5)]
    for k, value in p.terms():
        pieces[int(k[h])][k[:h] + (0,) + k[h + 1 :]] = value
    q = sum(
        ctx.from_dict(row) * (other * w[h]) ** i * (1 + w[h]) ** (4 - i)
        for i, row in enumerate(pieces)
    )
    squares(q)
    args = list(w)
    args[h] += other
    squares(derivative(word, j).compose(*args))


def reduce_cases(data, words):
    assert data.keys() == words.keys()
    counts = Counter(v[0] for v in data.values())
    print(counts, flush=True)
    pending = {}
    known = set()
    residual = set()
    for x, (kind, *args) in data.items():
        if kind == "avg":
            pending[x] = args[0]
            continue
        if kind == "open":
            residual.add(x)
        elif kind == "tree":
            assert tree(x, 0, 8)
        elif kind == "endavg":
            average(x, args[0], True, known)
        elif kind == "pair":
            link(x, 2)
        elif kind == "limit":
            limit(x, *args)
        elif kind == "tail":
            M, R = link(x, 3)
            assert len(M) == 3 and args[0] in (1, 2)
            p = test(x, args[0])
            for vals in charts(M, R):
                squares(p.compose(*vals))
        else:
            assert kind in (1, 2, "mix", "mean")
        known.add(x)
    print("Direct exceptions and reductions", len(residual), len(pending), flush=True)
    while pending:
        ready = [
            x for x, rows in pending.items() if all(c[0] in known for _, c in rows)
        ]
        assert ready
        for x in ready:
            rows = pending.pop(x)
            average(x, rows, False, known)
            if any(c[0] in residual for _, c in rows):
                residual.add(x)
            known.add(x)
    roots = sorted(x for x in residual if data[x] == ["open"])
    assert roots == (base / "open.txt").read_text().splitlines()
    assert len(roots) == 63
    print(
        "Conditional cases and unordered pairs",
        len(residual),
        sum(words[x] for x in residual),
    )
    return residual


def verify_direct(data):
    for x, (kind, *args) in data.items():
        if kind in (1, 2):
            squares(test(x, kind))
        elif kind == "mix":
            mixture(x, *args)
        elif kind == "mean":
            den, groups = args
            assert type(den) is int and den > 0
            mean(
                den * test(x, 2),
                {k: [[t, 5 * a] for t, a in group] for k, group in groups.items()},
            )


if __name__ == "__main__":
    with gzip.open(base / "disks.json.gz") as stream:
        data = json.load(stream)
    words, types = all_words()
    residual = reduce_cases(data, words)
    unresolved = {types[x][0] for x in residual}
    assert len({v[0] for v in types.values()}) == 50 and len(unresolved) == 15
    assert sorted(unresolved) == (base / "graphs.txt").read_text().splitlines()
    assert len(residual) == 84 and sum(words[x] for x in residual) == 168
    for x in residual:
        _, maximum, low, end = types[x]
        assert maximum in (6, 7) and 1 <= low <= 3 and end >= 5
    boundary(data)
    verify_direct(data)
    print("Reduction verified")
