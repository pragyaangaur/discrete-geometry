"""Check the supplementary proofs against the original private archives."""
from collections import Counter
import gzip
import importlib.util
from itertools import combinations
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "strict-spatial-cuts"
spec = importlib.util.spec_from_file_location("strict", PREVIOUS / "verify.py")
strict = importlib.util.module_from_spec(spec)
spec.loader.exec_module(strict)


def read(path):
    with gzip.open(path, "rt") as stream:
        return json.load(stream)


def mixture(word, terms):
    assert len(word) == 35 and set(word) <= set("012")
    total = Counter()
    mass = 0
    for weight, order in terms:
        assert type(weight) is int and weight > 0
        assert all(type(x) is int for x in order)
        assert sorted(map(abs, order)) == list(range(1, 8))
        mass += weight
        for x, y, z in combinations(order, 3):
            a, b, c = abs(x), abs(y), abs(z)
            # Vandermonde sign is the parity of the reordering.
            positive = x*y*z*(b-a)*(c-a)*(c-b) > 0
            total[tuple(sorted((a, b, c)))] += weight if positive else -weight
    assert mass > 0
    for t, digit in zip(combinations(range(1, 8), 3), word):
        assert total[t] == mass * (int(digit)-1)


if __name__ == "__main__":
    cases = read(strict.ARCHIVE)
    old = read(PREVIOUS / "proofs.json.gz")
    new = read(HERE / "additional.json.gz")
    assert len(old) == len(cases["doubled"]) == len(new["doubled"]) == 10272
    assert len(cases["ternary"]) == len(new["ternary"]) == 22129
    assert old.count(None) == 139
    sizes = Counter()
    for word, proof in zip(cases["ternary"], new["ternary"]):
        if proof is not None:
            mixture(word, proof)
            sizes[len(proof)] += 1
    assert sizes == {1: 1, 2: 73, 4: 427, 6: 1, 8: 36, 11: 1}
    count = 0
    for i, proof in enumerate(new["doubled"]):
        if proof is not None:
            assert old[i] is None
            _, parents, faces = cases["doubled"][i]
            strict.quadratic(parents, faces, proof)
            count += 1
    assert count == 34
    print("Mixtures by size", sizes)
    print("Remaining ternary", new["ternary"].count(None),
          "remaining doubled", old.count(None)-count)
