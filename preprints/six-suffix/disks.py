"""Recount disk pairs after the six-axis test."""

import gzip
import json
import sys
from collections import Counter
from itertools import combinations

from pathlib import Path

here = Path(__file__).resolve().parent
base = here.parent / "eight-step-disks"
sys.path.insert(0, str(base))
from verify import triples
from reduction import canon, triangulations

if not __debug__:
    raise RuntimeError("Enable assertions")


def main():
    cases = (here / "cases.txt").read_text().split()
    with gzip.open(base / "disks.json.gz") as stream:
        data = json.load(stream)
    old = set(
        (here.parent / "simple-restriction" / "remaining.txt").read_text().split()
    )
    assert len(old) == 10 and len(set(cases)) == 1 and set(cases) <= old
    remaining = old - set(cases)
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
    assert result == (9, 17, 23357)
    print(result)


if __name__ == "__main__":
    main()
