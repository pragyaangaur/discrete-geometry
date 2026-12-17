"""Replay the incident edge inequalities on the remaining incidence list."""

from collections import Counter
from itertools import permutations
from pathlib import Path
import sys
import polynomials

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / 'tree-incidence'
sys.path.insert(0, str(PREVIOUS))
import verify as incidence
from branches import obstruction
from identity import arc, constraints, linear, neg, sub

def factors(parent, faces):
    c, G, weak, strict, facets = constraints(parent, faces)
    rows = set(weak)
    for i, j in permutations(range(7), 2):
        for x in range(8):
            # The incidence number is +1 for a head and -1 for a tail.
            a = int(i + 1 == x) - int(parent[i] == x)
            b = int(j + 1 == x) - int(parent[j] == x)
            if a * b:
                rows.add(linear([(2, G[i][i]), (-2, G[j][j]),
                                 (-4*a*b, G[i][j]), (a*b, G[j][i])]))
    return c, G, sorted(rows), strict + facets, rows.difference(weak)


def replay(parent, faces, proof, counts):
    c, G, weak, strict, new = factors(parent, faces)

    def visit(rows, node):
        assert type(node) is list and node
        if node[0] != 'd':
            i, j, pos, nonpos = node
            assert type(i) is type(j) is int and 0 <= i < j < 7
            counts['splits'] += 1
            visit(rows + [G[i][j], G[j][i]], pos)
            visit(rows + [neg(G[i][j]), neg(G[j][i])], nonpos)
            return
        assert len(node) == 2
        counts['leaves'] += 1
        all_rows = rows + strict
        terms = []
        positive = False
        for index, weight in node[1]:
            assert type(weight) is int and weight > 0
            if type(index) is int:
                assert 0 <= index < len(all_rows)
                row = all_rows[index]
                positive |= index >= len(rows)
                if row in new:
                    counts['incident terms'] += 1
            else:
                assert type(index) is str and len(index) == 35 and set(index) <= set('02')
                row = sub(c, arc(index))
                counts['arc terms'] += 1
                positive = True
            terms.append((weight, row))
        assert positive and not any(linear(terms))

    visit(weak, proof)


def degree_test(parent, faces):
    degree = Counter(parent)
    degree.update(range(1, 8))
    active = set(x for t in faces for x in t)
    if any(degree[x] > 3 for x in active):
        return 'extreme'
    if any(degree[x] > 4 for x in range(8) if x not in active):
        return 'interior'
    return obstruction(parent, faces)


def audit(parents, lines, pairs, proofs):
    assert len(pairs) == len(proofs) == 18863
    assert len({j for j, i in pairs}) == len(pairs)
    assert len({i for j, i in pairs}) == 9276
    remaining = []
    counts = Counter()
    for (j, i), proof in zip(pairs, proofs):
        assert 0 <= j < len(lines)
        index, z, n, *v = map(int, lines[j].split())
        assert index == i and 0 <= z < 23 and len(v) == 3*n
        faces = [v[k:k+3] for k in range(0, len(v), 3)]
        tag = degree_test(parents[z], faces)
        if tag:
            assert proof == tag
            counts[tag] += 1
            continue
        if proof is None:
            remaining.append([j, i])
            continue
        replay(parents[z], faces, proof, counts)
        counts['excluded'] += 1
    assert counts['extreme'] == 2011 and counts['interior'] == 6
    assert counts['missing'] == 5317 and counts['orientation'] == 1102
    print(counts)
    print('Remaining pairs', len(remaining), 'classes', len({i for j, i in remaining}))
    return remaining


if __name__ == '__main__':
    polynomials.check()
    parents, lines = incidence.rebuild(PREVIOUS.parent)
    pairs = incidence.read(PREVIOUS / 'remaining.json.gz')
    proofs = incidence.read(HERE / 'proofs.json.gz')
    result = audit(parents, lines, pairs, proofs)
    assert result == incidence.read(HERE / 'remaining.json.gz')
    print('Independent replay passed.')
