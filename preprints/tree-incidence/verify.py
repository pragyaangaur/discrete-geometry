"""Rebuild the tree incidence list and verify linear exclusions."""
import gzip
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter
from itertools import combinations
from pathlib import Path

import identity

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

HERE = Path(__file__).resolve().parent


def read(path):
    with gzip.open(path, 'rt') as f:
        return json.load(f)


def rebuild(root):
    src = root/'seven-spatial-cuts'
    words = read(src/'remaining.json.gz')['ternary']
    old = read(root/'signed-arc-mixtures'/'additional.json.gz')['ternary']
    assert len(words) == len(old) == 22129 and old.count(None) == 21590
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        subprocess.run([sys.executable, '-B', src/'types7.py'], cwd=work, check=True)
        subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
                        HERE/'incidence.cpp', '-o', work/'incidence'], cwd=work, check=True)
        with (work/'targets.txt').open('w') as f:
            for i, word in enumerate(words):
                if old[i] is None:
                    print(word, i, file=f)
        subprocess.run([work/'incidence'], cwd=work, check=True)
        parents = [list(map(int, line.split())) for line in
                   (work/'inputs.txt').read_text().splitlines()[:23]]
        rows = (work/'links.txt').read_text().splitlines()
        assert len(rows) == 56593
        assert {int(line.split()[0]) for line in rows} == {i for i,v in enumerate(old) if v is None}
        return parents, rows


def boundary(p, faces):
    # Every step joins a pair of neighboring hull vertices and the tree is a path.
    edges = {tuple(sorted(e)) for t in faces for e in combinations(t, 2)}
    tree = [(a, b) for b, a in enumerate(p, 1)]
    degree = Counter(x for e in tree for x in e)
    return max(degree.values()) == 2 and all(e in edges for e in tree)


def audit(parents, rows, prev, proofs):
    assert len(rows) == len(proofs) == 56593 and len(prev) == 22129
    active = set()
    remaining = []
    counts = Counter()
    for j, (line, proof) in enumerate(zip(rows, proofs)):
        i, z, n, *v = map(int, line.split())
        assert len(v) == 3*n and 0 <= z < 23
        if prev[i] is not None:
            assert proof is None
            counts['previous'] += 1
            continue
        active.add(i)
        faces = [v[k:k+3] for k in range(0, len(v), 3)]
        if proof is not None:
            identity.verify(parents[z], faces, proof)
            counts['linear'] += 1
        elif boundary(parents[z], faces):
            counts['boundary'] += 1
        else:
            remaining.append([j, i])
    print('Classes in, out', len(active), len({i for j,i in remaining}))
    print('Pairs', counts, 'remaining', len(remaining))
    print('Linear proof statistics', identity.counts)
    return remaining


if __name__ == '__main__':
    root = HERE.parent
    parents, rows = rebuild(root)
    prev = read(root/'subdivision-mixtures'/'mixtures.json.gz')
    proofs = read(HERE/'proofs.json.gz')
    remaining = audit(parents, rows, prev, proofs)
    assert remaining == read(HERE/'remaining.json.gz')
