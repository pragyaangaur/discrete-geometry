"""Verify extra quadratic rows formed with signed path comparisons."""
from collections import Counter
import gzip
import importlib.util
from itertools import combinations
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PREVIOUS = ROOT/"strict-spatial-cuts"
spec = importlib.util.spec_from_file_location("strict", PREVIOUS/"verify.py")
strict = importlib.util.module_from_spec(spec)
spec.loader.exec_module(strict)


def read(p):
    with gzip.open(p, "rt") as f:
        return json.load(f)


def verify(p, faces, proof):
    c, G, weak, H, facets = strict.constraints(p, faces)
    rows = H + facets + weak
    cut = len(H) + len(facets)
    pairs = list(combinations(range(7), 2))
    total = Counter()
    positive = False
    arcs = 0
    for u, v, k in proof:
        assert type(u) is int and type(k) is int
        if u == -2:
            assert type(v) is int and 0 <= v < len(strict.relations())
            for pair, x in strict.relations()[v]:
                total[pair] += k*x
            continue
        assert k > 0
        if u == -1:
            assert type(v) is int and 0 <= v < len(pairs)
            i, j = pairs[v]
            a, b = G[i][j], G[j][i]
        else:
            assert 0 <= u < len(rows)
            a = rows[u]
            if type(v) is list:
                assert len(v) == 35 and all(type(x) is int and abs(x) == 1 for x in v)
                word = ''.join(str(x+1) for x in v)
                b = strict.sub(c, strict.arc(word))
                arcs += 1
                positive |= u < cut
            else:
                assert type(v) is int and u <= v < len(rows)
                b = rows[v]
                positive |= v < cut
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        total[min(i,j), max(i,j)] += k*x*y
    assert positive and not any(total.values())
    return arcs


def audit(items):
    cases = read(strict.ARCHIVE)['doubled']
    old = read(PREVIOUS/'proofs.json.gz')
    more = read(ROOT/'signed-arc-mixtures'/'additional.json.gz')['doubled']
    assert len(old) == len(cases) == len(more) == 10272
    eligible = {i for i in range(len(old)) if old[i] is None and more[i] is None}
    assert len(eligible) == 105
    seen = set()
    arcs = 0
    for i, proof in items:
        assert i in eligible and i not in seen
        seen.add(i)
        if proof is not None:
            arcs += verify(*cases[i][1:], proof)
            eligible.remove(i)
    print('Checked', len(seen), 'used', arcs, 'arc products. Remaining', len(eligible))
    return eligible

if __name__ == "__main__":
    proofs = read(HERE/"products.json.gz")
    assert len(proofs) == 10272
    remaining = audit((i, q) for i, q in enumerate(proofs) if q is not None)
    assert len(remaining) == 0
