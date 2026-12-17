"""Hull adjacency and signs of branch transversals."""
from itertools import product, combinations
from identity import sign


def obstruction(parent, faces):
    required = {}
    links = {}
    for a in range(8):
        nxt = {}
        for f in faces:
            if a in f:
                i = f.index(a)
                nxt[f[(i+1)%3]] = f[(i+2)%3]
        if not nxt:
            continue
        order = [min(nxt)]
        while len(order) < len(nxt):
            order.append(nxt[order[-1]])
        assert len(set(order)) == len(nxt) and nxt[order[-1]] == order[0]
        links[a] = order
        for triple in combinations(order, 3):
            t = (a, *triple)
            required[tuple(sorted(t))] = sign(t)
    for f in faces:
        for x in range(8):
            if x not in f:
                t = (*f, x)
                required[tuple(sorted(t))] = sign(t)

    edges = list(enumerate(parent, 1))
    tests = []
    for a, order in links.items():
        parts = [{x} for x in range(8) if x != a]
        for i, j in edges:
            if a in (i, j):
                continue
            left = next(g for g in parts if i in g)
            right = next(g for g in parts if j in g)
            parts.remove(right)
            left.update(right)
        if any(g.isdisjoint(order) for g in parts):
            return 'missing'
        if len(parts) == 3:
            parts.sort(key=lambda g: next(k for k, x in enumerate(order) if x in g))
            tests.extend((a, *t) for t in product(*parts))
    for t in tests:
        if required.setdefault(tuple(sorted(t)), sign(t)) != sign(t):
            return 'orientation'
    return None
