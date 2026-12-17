"""Independent exact six-step comparison for the direct proof of Paper 147.

Run with assertions enabled and python-flint. Only three JSON files are read.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import prod
import json
from pathlib import Path

from flint import fmpz_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

PRE = Path(__file__).resolve().parents[1] / "preprints"
E = tuple(range(6))
V = tuple(range(7))
I = tuple(combinations(E, 3))
PAIRS = tuple(combinations(E, 2))
ALL = frozenset(V)


def connected(nodes, adj):
    if not nodes:
        return False
    seen = {next(iter(nodes))}
    while True:
        more = set().union(*(adj[v] for v in seen)) & nodes
        if more <= seen:
            return seen == nodes
        seen.update(more)


def boundaries(nodes):
    # A facial triangle has connected complement. Any other triangle separates.
    n = len(nodes)
    edges = tuple(combinations(sorted(nodes), 2))
    for absent in combinations(edges, len(edges) - 3*n + 6):
        adj = {i: nodes - {i} for i in nodes}
        for i, j in absent:
            adj[i] = adj[i] - {j}
            adj[j] = adj[j] - {i}
        if min(map(len, adj.values())) < 3:
            continue
        if any(len(adj[i] & adj[j]) < 2 for i in nodes for j in adj[i] if i < j):
            continue
        faces = [(i, j, k) for i in sorted(nodes) for j in adj[i] if j > i
                 for k in adj[i] & adj[j] if k > j
                 and connected(nodes - {i, j, k}, adj)]
        if len(faces) != 2*n-4:
            continue
        if set(Counter(e for f in faces for e in combinations(f, 2)).values()) != {2}:
            continue
        # Require one cycle at every vertex, and propagate orientation.
        links = {i: {j: set() for j in adj[i]} for i in nodes}
        for f in faces:
            for i, j, k in permutations(f):
                links[i][j].add(k)
        if any(not connected(adj[i], links[i]) for i in nodes):
            continue
        todo = [min(faces)]
        result = set()
        while todo:
            i, j, k = todo.pop()
            face = min((i, j, k), (j, k, i), (k, i, j))
            if face in result:
                continue
            result.add(face)
            for x, y, z in ((i, j, k), (j, k, i), (k, i, j)):
                other, = links[x][y] - {z}
                todo.append((y, x, other))
        if len(result) == len(faces):
            yield tuple(sorted(result)), adj


def trees():
    covered = set()
    for p in product(*(range(i) for i in range(1, 7))):
        def edges(order):
            return frozenset(tuple(sorted((order[a], order[i])))
                             for i, a in enumerate(p, 1))
        if edges(V) in covered:
            continue
        covered.update(edges(q) for q in permutations(V))
        paths = [frozenset()]
        for i, a in enumerate(p):
            paths.append(paths[a] | {i})
        cuts = [frozenset(i for i in V if e in paths[i]) for e in E]
        yield p, paths, cuts
    assert len(covered) == 7**5


def sign(seq):
    return (-1)**sum(i > j for i, j in combinations(seq, 2))


BASIS = {p: (i, sign(p)) for i, t in enumerate(I) for p in permutations(t)}


def expand(rows):
    out = [0]*20
    for a, b, c in rows:
        for t in product(a, b, c):
            if t in BASIS:
                i, s = BASIS[t]
                out[i] += s
    return tuple(out)


def cases():
    shapes = list(trees())
    assert len(shapes) == 11
    for n, expected in enumerate((1, 10, 195, 5712), 4):
        full = list(boundaries(frozenset(range(n))))
        assert len(full) == expected
        for labels in combinations(V, n):
            active = frozenset(labels)
            for faces, graph in full:
                adj = {labels[i]: {labels[j] for j in graph[i]} for i in graph}
                F = tuple(tuple(labels[i] for i in f) for f in faces)
                for p, paths, cuts in shapes:
                    if all(connected(side & active, adj) and
                           connected(active-side, adj) for side in cuts):
                        c = expand(tuple(paths[i] for i in f) for f in F)
                        yield p, F, c, paths


SWITCHES = tuple(sum((len(set(t) & s) % 2) << i for i, t in enumerate(I))
                 for k in range(7) for s in map(set, combinations(E, k)))


@cache
def switches(mask):
    return {m & mask for m in SWITCHES}


@cache
def remap(order):
    return [BASIS[tuple(order[i] for i in t)] for t in I]


def key(c, order):
    support = neg = 0
    for i, (j, s) in enumerate(remap(order)):
        if c[j]:
            support |= 1 << i
            if c[j]*s < 0:
                neg |= 1 << i
    return support, min(neg ^ q for q in switches(support))


@cache
def orders(mask):
    counts = [[0]*6 for _ in E]
    for k, t in enumerate(I):
        if mask >> k & 1:
            for i, j in product(t, repeat=2):
                counts[i][j] += 1
    rows = [tuple(sorted(row)) for row in counts]
    groups = [[i for i in E if rows[i] == r] for r in sorted(set(rows))]
    return tuple(sum(g, ()) for g in product(*(permutations(a) for a in groups)))


def support(c):
    return sum(bool(x) << i for i, x in enumerate(c))


def coverage(classes):
    index = {}
    for i, c in enumerate(classes):
        assert len(c) == 20 and all(type(x) is int and abs(x) <= 1 for x in c)
        for order in orders(support(c)):
            assert index.setdefault(key(c, order), i) == i
    seen, doubled = set(), []
    for count, (p, F, c, paths) in enumerate(cases(), 1):
        if max(map(abs, c)) > 1:
            doubled.append((p, F, c, paths))
        else:
            seen.add(index[key(c, orders(support(c))[0])])
    assert count == 40097 and len(doubled) == 112 and len(seen) == len(classes) == 1382
    print(count, "pairs,", len(seen), "ternary classes,", len(doubled), "doubled cases", flush=True)
    return sorted(doubled)


def linear(terms):
    out = [0]*20
    for scale, row in terms:
        for i, val in enumerate(row):
            out[i] += scale*val
    return tuple(out)


def rows(case):
    p, faces, c, paths = case

    @cache
    def det(i, j, k):
        return expand([(paths[i], paths[j], paths[k])])

    def inside(i, j, k, h):
        return linear([(1, det(i, j, k)), (-1, det(j, k, h)),
                       (1, det(i, k, h)), (-1, det(i, j, h))])

    def replace(i, j):
        row = [0]*20
        for val, tri in zip(c, I):
            if i in tri:
                t = tuple(j if x == i else x for x in tri)
                if t in BASIS:
                    k, s = BASIS[t]
                    row[k] += val*s
        return tuple(row)

    g = [[replace(i, j) for j in E] for i in E]
    weak = [inside(*f, x) for f in faces for x in V if x not in f]
    for i, a in enumerate(p):
        for x in V:
            if x not in (a, i+1):
                start, end = (i+1, x) if i in paths[x] else (x, a)
                weak.append(linear(((j in paths[end])-(j in paths[start]), g[i][j])
                                   for j in E))
    for i, j in PAIRS:
        for s in (1, -1):
            weak.append(linear([(1, g[i][i]), (1, g[j][j]), (s, g[i][j]), (s, g[j][i])]))
    weak.extend(g[i][i] for i in E)
    links = set()
    for i in V:
        arcs = {}
        for f in faces:
            if i in f:
                a, b = f[(f.index(i)+1) % 3], f[(f.index(i)+2) % 3]
                arcs[a] = b
        for a, b, h in combinations(sorted(arcs), 3):
            x = arcs[a]
            while x not in (b, h):
                x = arcs[x]
            links.add(inside(i, a, b, h) if x == b else inside(i, a, h, b))
    return weak + sorted(links), g


def doubled_proofs(cases, proofs):
    assert len(cases) == len(proofs)
    arc = {key([1]*20, order) for order in permutations(E)}
    leaves = 0
    for case, proof in zip(cases, proofs):
        weak, g = rows(case)

        def visit(node, available):
            if isinstance(node, dict):
                i, j = node["pair"]
                assert type(i) is type(j) is int and 0 <= i < j < 6
                pos, neg = node["choices"]
                pair = [g[i][j], g[j][i]]
                return visit(pos, available+pair) + visit(
                    neg, available+[tuple(-x for x in r) for r in pair])
            terms = []
            strict = False
            for weight, idx in node:
                assert type(weight) is int and weight > 0
                if type(idx) is int:
                    assert 0 <= idx < len(available)
                    terms.append((weight, available[idx]))
                else:
                    assert len(idx) == 20 and all(type(x) is int and abs(x) == 1 for x in idx)
                    assert key(idx, E) in arc
                    terms.extend([(weight, case[2]), (-weight, idx)])
                    strict = True
            assert strict and not any(linear(terms))
            return 1

        leaves += visit(proof, weak)
    assert leaves == 121
    print(leaves, "linear contradictions verified", flush=True)


# Work in the square roots of the six weights. Never divide out a weight.
R = fmpz_mpoly_ctx.get(tuple("abcdef"))
ZERO = R.constant(0)
ROOTS = R.gens()
TRIPLES = [prod(ROOTS[i] for i in t) for t in I]
E3 = sum(x*x for x in TRIPLES)
B6 = sum(x*x for x in ROOTS)*sum(prod(ROOTS[i]**2 for i in t) for t in combinations(E, 5))


def wedge(left, right):
    answer = {}
    for a, x in left.items():
        for b, y in right.items():
            if set(a).isdisjoint(b):
                idx = tuple(sorted(a+b))
                answer[idx] = answer.get(idx, ZERO)+sign(a+b)*x*y
    return answer


def invariants(form):
    matrix = []
    for i in E:
        link = {tuple(j for j in t if j != i): (-1)**t.index(i)*v
                for t, v in form.items() if i in t}
        five = wedge(link, form)
        matrix.append([(-1)**j*five.get(E[:j]+E[j+1:], ZERO) for j in E])
    trace = sum(matrix[i][j]*matrix[j][i] for i in E for j in E)
    norm = sum(x*x for row in matrix for x in row)
    skew = {(i, j): matrix[i][j]-matrix[j][i] for i, j in PAIRS}
    cube = wedge(wedge(skew, skew), skew).get(E, ZERO)
    return norm-trace/3, cube/6  # 4D, 8T


def normal_form():
    a, b, c, d, h, _ = ROOTS
    form = {(0, 1, 2): a, (0, 4, 5): b, (1, 3, 5): -c,
            (2, 3, 4): d, (3, 4, 5): h}
    D4, T8 = invariants(form)
    S = b*b+c*c+d*d
    L = (b*c)**2+(b*d)**2+(c*d)**2
    X = a*b*c*d
    assert D4 == 4*(a*a*(S+h*h)+L-2*X)
    assert T8 == 8*((a*a+S)*X-a*a*L-(b*c*d)**2)
    assert -2*T8-8*a*a*(L-2*X) == 8*((a*a-S)*L+S*(L-2*X)+2*(b*c*d)**2)


def nonnegative(poly):
    return all(v >= 0 for v in poly.coeffs())


def test(c, extra):
    form = {t: x*v for t, x, v in zip(I, c, TRIPLES) if x}
    D4, T8 = invariants(form)
    missing = E3-sum(x*x for x in form.values())
    R4 = D4+4*(E3*missing-B6)
    cost = 4*missing*B6+R.from_dict({e: abs(v) for e, v in T8.to_dict().items()})
    first = 9*E3*R4-10*cost
    if extra is None and nonnegative(first):
        return 0
    second = (9*E3**2-10*B6)*R4-9*E3*cost
    if extra is None:
        assert nonnegative(second)
        return 1
    mode, squares = extra
    assert type(mode) is int and mode in (0, 1) and squares
    p = (first, second)[mode]
    scale = 1
    for u, v, num, den in squares:
        assert len(u) == len(v) == 6
        assert all(type(x) is int and x >= 0 for x in u+v)
        assert type(num) is type(den) is int and min(num, den) > 0
        diff = R.from_dict({tuple(u): 1}) - R.from_dict({tuple(v): 1})
        p = den*p-scale*num*diff**2
        scale *= den
    assert nonnegative(p)
    return 2


def main():
    normal_form()
    folder = PRE / "six-arbitrary-spatial-lengths"
    classes = json.loads((folder / "classes.json").read_text())
    doubled_proofs(coverage(classes), json.loads((PRE / "six-segment-cuts/proofs.json").read_text()))
    raw = json.loads((folder / "direct.json").read_text())
    extras = {i: (m, rows) for i, m, rows in raw}
    assert len(extras) == len(raw) == 3
    counts = Counter(test(c, extras.get(i)) for i, c in enumerate(classes))
    assert counts == {0: 1362, 1: 17, 2: 3}
    print("Polynomial tests:", counts[0], "first,", counts[1], "second,",
          counts[2], "with", sum(len(rows) for _, rows in extras.values()), "squares")


if __name__ == "__main__":
    main()
