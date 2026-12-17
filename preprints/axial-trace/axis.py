"""Verify the trace certificates and propagate the disk dependencies."""

import gzip
import json
import sys
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path

here = Path(__file__).resolve().parent
base = here.parent / "eight-step-disks"
sys.path.insert(0, str(base))
from reduction import canon, triangulations, charts, link
from verify import E, I, blade, ctx, invariants, mul, squares, strip, test, triples, w

if not __debug__:
    raise RuntimeError("Enable assertions")


def raw(word, h, g=None, residual=False):
    form = {blade(t): int(v) - 1 for t, v in zip(triples, word) if v != "1"}
    links = [strip(form, i) for i in I]
    diagonal = [mul(mul(x, x), form) for x in links]
    tr = axis = 0
    for j in I:
        k = 255 ^ (1 << j)
        weight = prod(w[i] for i in I if i != j)
        tr += weight * sum(w[i] * diagonal[i].get(k, 0) for i in I) ** 2
        axis += weight * (w[h] * diagonal[h].get(k, 0)) ** 2
    norm = invariants(form, w)[3]
    p = test(word, 2)
    assert p.degrees()[h] <= 4
    b = sum(w) - w[h]
    assert (axis // w[h]) * w[h] == axis
    q = p + E * (10 * norm + 18 * tr - 72 * (norm - axis) - 144 * b * (axis // w[h]))
    if g is None:
        return p, q
    # Contract with the unnormalized sum of the two weighted axes.
    outside = set(I) - {h, g}
    centers = outside.copy()
    for t in combinations(outside, 2):
        difference = links[h].get(blade(t), 0) - links[g].get(blade(t), 0)
        if difference:
            assert abs(difference) == 1
            centers.intersection_update(t)
    assert centers
    factor = 32 if centers == outside else 35
    cross = mul(mul(links[h], links[g]), form)
    pair = w[h] + w[g]
    n = 0
    for j in I:
        k = 255 ^ (1 << j)
        weight = prod(w[i] for i in I if i != j)
        n += (
            weight
            * (
                w[h] ** 2 * diagonal[h].get(k, 0)
                + 2 * w[h] * w[g] * cross.get(k, 0)
                + w[g] ** 2 * diagonal[g].get(k, 0)
            )
            ** 2
        )
    if residual:
        outside_norm = sum(
            prod(w[j] for j in t) for t in combinations(outside, 3) if blade(t) in form
        )
        diff = sum(
            w[i]
            * w[j]
            * (links[h].get(blade((i, j)), 0) - links[g].get(blade((i, j)), 0)) ** 2
            for i, j in combinations(outside, 2)
        )
        loss = pair * outside_norm + w[h] * w[g] * diff
        num = (
            (p + E * (18 * tr - 30 * norm)) * pair**3
            + 40 * E * n * pair
            - 280 * n * loss
        )
        assert num // pair**3 * pair**3 == num
        return p, num // pair**3
    num = (p + E * (18 * tr - 50 * norm)) * pair**3 + E * n * (
        60 * pair - factor * (sum(w) - pair)
    )
    assert num // pair**3 * pair**3 == num
    return p, num // pair**3


def bounded(p, h, b):
    parts = [{} for _ in range(5)]
    for k, v in p.terms():
        parts[int(k[h])][k[:h] + (0,) + k[h + 1 :]] = v
    small = sum(
        ctx.from_dict(part) * (b * w[h]) ** j * (1 + w[h]) ** (4 - j)
        for j, part in enumerate(parts)
    )
    return small


def certificate(word, h):
    p, q = raw(word, h)
    b = sum(w) - w[h]
    small = bounded(p, h, 8 * b)
    values = list(w)
    values[h] += 8 * b
    return small, q.compose(*values)


def paired(word, h):
    M, R = link(word, 3)
    assert len(M) == 3 and M[0] == h
    p, q = raw(word, h)
    for j, v in enumerate(charts(M, R)):
        a = p.compose(*v)
        if j == 1:
            yield a
            continue
        b = sum(v) - v[h]
        yield bounded(a, h, 5 * b)
        v[h] += 5 * b
        z = q.compose(*v)
        if R == [3, 4, 5]:
            yield z
        elif j:
            yield b * z
        else:
            x, y = (4, 6) if h == 0 else (2, 0)
            for m, n in [(x, y), (y, x)]:
                t = list(w)
                t[m] += w[n]
                yield z.compose(*t)


def double(word, indices):
    h, g, *split = indices
    p = test(word, 2)
    b = sum(w) - w[h] - w[g]
    yield bounded(bounded(p, h, 2 * b), g, 2 * b)
    for j, k in [(h, g), (g, h)]:
        if h == 2:
            q = bounded(raw(word, j)[1], k, w[j])
        else:
            q = raw(word, j, k)[1]
        for order in ([split, split[::-1]] if split else [[]]):
            values = list(w)
            if order:
                a, d = order
                values[a] += w[d]
            values[j] += 2 * (sum(values) - values[h] - values[g])
            yield q.compose(*values)


def residual_tests(word, row):
    h, g, a, d = row
    p, q = raw(word, h, g, True)
    b = sum(w) - w[h] - w[g]
    yield b**a * bounded(bounded(p, h, b), g, b)
    for i in (h, g):
        v = list(w)
        v[i] += b
        yield b**d * q.compose(*v)


def main():
    with gzip.open(base / "disks.json.gz") as stream:
        data = json.load(stream)
    old = set((base / "open.txt").read_text().split())
    assert old == {x for x, row in data.items() if row == ["open"]}
    cases = json.loads((here / "axes.json").read_text())
    assert cases.keys() <= old and len(cases) == 7
    for x, h in cases.items():
        print(x, h, tuple(map(squares, certificate(x, h))))
    extra = json.loads((here / "paired.json").read_text())
    assert len(extra) == 3 and extra.keys() <= old - cases.keys()
    for x, h in extra.items():
        print(x, h, tuple(map(squares, paired(x, h))), flush=True)
    morecases = json.loads((here / "double.json").read_text())
    assert morecases.keys() <= old - cases.keys() - extra.keys()
    for x, indices in morecases.items():
        print(x, indices, tuple(map(squares, double(x, indices))), flush=True)
    last = json.loads((here / "residual.json").read_text())
    assert last.keys() <= old - cases.keys() - extra.keys() - morecases.keys()
    for x, row in last.items():
        print(x, row, tuple(map(squares, residual_tests(x, row))), flush=True)
    remaining = old - cases.keys() - extra.keys() - morecases.keys() - last.keys()
    assert sorted(remaining) == (here / "remaining.txt").read_text().split()
    covered = {x for x, row in data.items() if row[0] != "avg" and x not in remaining}
    while True:
        more = {
            x
            for x, row in data.items()
            if row[0] == "avg" and all(t[0] in covered for _, t in row[1])
        }
        if more <= covered:
            break
        covered.update(more)
    disks = []
    for faces in triangulations(0, 8):
        edges = {t for f in faces for t in combinations(f, 2) if 1 < t[1] - t[0] < 8}
        vector = [
            sum(i < a <= j < b <= k < c for a, b, c in faces) for i, j, k in triples
        ]
        disks.append((edges, vector))
    counts = Counter(
        canon("".join(str(1 + a - b) for a, b in zip(x, y)), 8)
        for (l, x), (r, y) in combinations(disks, 2)
        if not l & r
    )
    assert counts.keys() == data.keys() and sum(counts.values()) == 23391
    result = len(remaining), len(data) - len(covered), sum(counts[x] for x in covered)

    assert result == (27, 45, 23301)
    print(result)


if __name__ == "__main__":
    main()
