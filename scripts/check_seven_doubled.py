"""Check all doubled cases in the 21 actual scalar step coordinates.

Uses only the Python standard library. In particular, the quadratic
identities do not rely on a list of Pluecker generators.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError("Enable assertions.")

base = Path(__file__).resolve().parents[1] / "preprints"
edges = range(7)
labels = range(8)
triples = list(combinations(edges, 3))
pairs = list(combinations(edges, 2))
idx = {t: i for i, t in enumerate(triples)}
stats = Counter()


def read(name):
    with gzip.open(base / name) as source:
        return json.load(source)


def parity(i, j, k):
    assert len({i, j, k}) == 3
    return 1 if (i - j) * (j - k) * (k - i) > 0 else -1


def combine(terms):
    result = [0] * 35
    for weight, row in terms:
        for i, x in enumerate(row):
            result[i] += weight * x
    return tuple(result)


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def paths(parents):
    paths = [frozenset()]
    for i, j in enumerate(parents):
        assert 0 <= j <= i
        paths.append(paths[j] | {i})
    return paths


@lru_cache(None)
def triangle(a, b, c):
    """Coefficient vector of the determinant of three rooted positions."""
    row = [0] * 35
    for i, j, k in product(a, b, c):
        if len({i, j, k}) == 3:
            row[idx[tuple(sorted((i, j, k)))]] += parity(i, j, k)
    return tuple(row)


@lru_cache(150000)
def inside(a, b, c, d):
    # Negative oriented tetrahedron, expanded along the affine column.
    return combine(
        [
            (1, triangle(a, b, c)),
            (-1, triangle(a, b, d)),
            (1, triangle(a, c, d)),
            (-1, triangle(b, c, d)),
        ]
    )


def gradient(volume):
    """G_ij is the first variation from moving step i along step j."""
    G = [[[0] * 35 for j in edges] for i in edges]
    for t, value in zip(triples, volume):
        for i in t:
            l, r = sorted(set(t) - {i})
            for j in edges:
                if j != l and j != r:
                    G[i][j][idx[tuple(sorted((j, l, r)))]] += (
                        value * parity(i, l, r) * parity(j, l, r)
                    )
    return [[tuple(row) for row in g] for g in G]


def rows(parents, faces):
    p = paths(parents)
    volume = combine((1, triangle(p[a], p[b], p[c])) for a, b, c in faces)
    assert max(map(abs, volume)) == 2
    G = gradient(volume)
    weak = set()
    for i, parent in enumerate(parents):
        for vertex in labels:
            if vertex in (parent, i + 1):
                continue
            a, b = (vertex, i + 1) if i in p[vertex] else (parent, vertex)
            weak.add(combine((1 if j in p[a] else -1, G[i][j]) for j in p[a] ^ p[b]))
    for i, j in pairs:
        for s in (-1, 1):
            weak.add(combine([(1, G[i][i]), (1, G[j][j]), (s, G[i][j]), (s, G[j][i])]))
    strict = set()
    links = [{} for _ in labels]
    for face in faces:
        a, b, c = face
        for d in labels:
            if d not in face:
                strict.add(inside(p[a], p[b], p[c], p[d]))
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            assert j not in links[i]
            links[i][j] = k
    for a, link in enumerate(links):
        if not link:
            continue
        cycle = [next(iter(link))]
        for _ in range(len(link) - 1):
            cycle.append(link[cycle[-1]])
        assert set(cycle) == set(link) and link[cycle[-1]] == cycle[0]
        for b, c, d in combinations(cycle, 3):
            strict.add(inside(p[a], p[b], p[c], p[d]))
    diagonal = [G[i][i] for i in edges]
    return (
        volume,
        G,
        sorted(weak),
        diagonal + [minus(volume, x) for x in diagonal] + [volume] + sorted(strict),
    )


@lru_cache(None)
def orderings():
    # Enumerate every order and every choice of step signs directly.
    signs = [
        tuple(s[i] * s[j] * s[k] for i, j, k in triples)
        for s in product((-1, 1), repeat=7)
    ]
    result = set()
    for p in permutations(edges):
        row = tuple(parity(p[i], p[j], p[k]) for i, j, k in triples)
        for s in signs:
            result.add(tuple(a * b for a, b in zip(s, row)))
    assert len(result) == 46080
    return result


def subdivision(code):
    assert len(code) == 25 and all(type(i) is int for i in code)
    assert sorted(map(abs, code[:7])) == list(range(1, 8))
    cursor = 7
    coeff = {}

    def expand(order, offset):
        nonlocal cursor
        if len(order) < 3:
            return
        split, s, t = code[cursor : cursor + 3]
        cursor += 3
        n = split - offset
        assert 0 < n < len(order) and abs(s) <= 1 and abs(t) <= 1 and s * t >= 0
        left, right = order[:n], order[n:]
        expand(left, offset)
        expand(right, split)
        for size in (1, 2):
            for l, r in product(
                combinations(left, size), combinations(right, 3 - size)
            ):
                x, y, z = l + r
                i, j, k = map(abs, (x, y, z))
                target = tuple(sorted((i - 1, j - 1, k - 1)))
                assert target not in coeff
                coeff[target] = (
                    (s if size == 2 else t)
                    * parity(i, j, k)
                    * (1 if x * y * z > 0 else -1)
                )

    expand(code[:7], 0)
    assert not any(code[cursor:])
    return tuple(coeff[t] for t in triples)


def linear(data, node):
    volume, G, weak, strict = data
    if node[0] != "d":
        i, j, positive, negative = node
        assert type(i) is type(j) is int and 0 <= i < j < 7
        for s, child in ((1, positive), (-1, negative)):
            branch = [tuple(s * z for z in row) for row in (G[i][j], G[j][i])]
            linear((volume, G, weak + branch, strict), child)
        stats["splits"] += 1
        return
    joined = weak + strict
    terms = []
    positive = False
    for selector, numerator in node[1]:
        assert type(numerator) is int and numerator > 0
        if type(selector) is int:
            assert 0 <= selector < len(joined)
            positive |= selector >= len(weak)
            row = joined[selector]
        else:
            positive = True
            if type(selector) is str:
                arc = tuple(int(x) - 1 for x in selector)
                assert arc in orderings()
            else:
                arc = subdivision(selector)
                stats["subdivision rows"] += 1
            row = minus(volume, arc)
        terms.append((numerator, row))
    assert positive and not any(combine(terms))
    stats["linear leaves"] += 1


# Each determinant term contains three of 21 variables. The product
# of two terms has exponents at most two, so two bits per variable suffice.
def determinant(t):
    for i, j, k in permutations(t):
        yield (1 << (2 * i)) + (1 << (2 * (7 + j))) + (1 << (2 * (14 + k))), parity(
            i, j, k
        )


@lru_cache(None)
def expanded(i, j):
    result = Counter()
    for (x, s), (y, t) in product(determinant(triples[i]), determinant(triples[j])):
        result[x + y] += s * t
    return result


def quadratic(data, proof):
    volume, G, weak, strict = data
    joined = strict + weak
    positive = False
    coefficients = Counter()
    for i, j, n in proof:
        assert type(i) is int and type(n) is int
        if i == -2:
            # Discard the entire claimed Pluecker correction. Require
            # literal cancellation of the other products in 21 variables.
            continue
        assert n > 0
        if i == -1:
            assert type(j) is int and 0 <= j < len(pairs)
            a, b = pairs[j]
            u, v = G[a][b], G[b][a]
        else:
            assert 0 <= i < len(joined)
            u = joined[i]
            if type(j) is list:
                assert all(type(x) is int for x in j) and tuple(j) in orderings()
                v = minus(volume, j)
                positive |= i < len(strict)
                stats["arc products"] += 1
            else:
                assert type(j) is int and 0 <= j < len(joined)
                v = joined[j]
                positive |= max(i, j) < len(strict)
        for a, x in enumerate(u):
            if x:
                for b, y in enumerate(v):
                    if y:
                        coefficients[min(a, b), max(a, b)] += n * x * y
    assert positive
    total = Counter()
    for (i, j), c in coefficients.items():
        if c:
            for monomial, sign in expanded(i, j).items():
                total[monomial] += sign * c
    assert not any(total.values())
    stats["quadratic"] += 1


def audit():
    stats.clear()
    cases = read("seven-spatial-cuts/remaining.json.gz")["doubled"]
    first = read("strict-spatial-cuts/proofs.json.gz")
    second = read("signed-arc-mixtures/additional.json.gz")["doubled"]
    third = read("quadratic-arc-products/products.json.gz")
    assert len(cases) == 10272
    for (_, parents, faces), old, more, last in zip(
        cases, first, second, third, strict=True
    ):
        assert sum(item is not None for item in (old, more, last)) == 1
        data = rows(parents, faces)
        if old is not None:
            family, proof = old
            if family == "l":
                linear(data, proof)
                continue
            assert family == "q"
        else:
            proof = more if more is not None else last
        quadratic(data, proof)
    print(stats)
    assert stats == Counter(
        splits=775,
        quadratic=638,
        **{"linear leaves": 10409, "arc products": 9062, "subdivision rows": 6782}
    )


if __name__ == "__main__":
    audit()
