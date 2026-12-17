"""Recompute the paired-link exclusions from the original ternary words."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def read(path):
    with gzip.open(path, "rt") as source:
        return json.load(source)


def obstruction(word):
    """Return a pair with too few common triples and proportional links."""
    assert len(word) == 35 and set(word) <= set("012")
    rows = [{} for _ in range(7)]
    counts = Counter()
    for triple, digit in zip(combinations(range(7), 3), word):
        if digit == "1":
            continue
        counts.update(combinations(triple, 2))
        for pos, i in enumerate(triple):
            outside = triple[:pos] + triple[pos+1:]
            rows[i][outside] = (-1)**pos * (int(digit)-1)
    for i, j in combinations(range(7), 2):
        if counts[i, j] >= 3:
            continue
        left = {k: v for k, v in rows[i].items() if j not in k}
        right = {k: v for k, v in rows[j].items() if i not in k}
        if left == right or left == {k: -v for k, v in right.items()}:
            return i, j
    return None


def audit(folder):
    words = read(folder.parent / "seven-spatial-cuts/remaining.json.gz")["ternary"]
    source = read(folder.parent / "link-derivatives/remaining.json.gz")
    classes = {i for j, i in source}
    assert len(source) == len(dict(source)) == 3072 and len(classes) == 1944
    assert all(0 <= i < len(words) for i in classes)
    excluded = {i for i in classes if obstruction(words[i]) is not None}
    result = [[j, i] for j, i in source if i not in excluded]
    assert len(excluded) == 474 and len(result) == 2235
    assert len({i for j, i in result}) == 1470
    assert result == read(folder / "remaining.json.gz")
    print("Verified 474 exclusions and 2235 remaining pairs in 1470 classes.")


if __name__ == "__main__":
    audit(Path(__file__).resolve().parent)
