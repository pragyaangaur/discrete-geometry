"""Check binary subdivision mixtures using only integer arithmetic."""
from collections import Counter
import gzip
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

HERE = Path(__file__).resolve().parent
TRIPLES = list(combinations(range(1, 8), 3))


def read(path):
    with gzip.open(path, "rt") as stream:
        return json.load(stream)


def row(code):
    """Construct each mixed product by selecting a pair and a singleton."""
    assert len(code) == 25 and all(type(x) is int for x in code)
    order = code[:7]
    assert sorted(map(abs, order)) == list(range(1, 8))
    terms = {}
    cursor = 7

    def add(x, y, z, factor):
        a, b, c = abs(x), abs(y), abs(z)
        key = tuple(sorted((a, b, c)))
        assert key not in terms
        sign = 1 if x*y*z*(b-a)*(c-a)*(c-b) > 0 else -1
        terms[key] = sign * factor

    def expand(lo, hi):
        nonlocal cursor
        if hi-lo < 3:
            return
        mid, s, t = code[cursor:cursor+3]
        cursor += 3
        assert lo < mid < hi
        assert -1 <= s <= 1 and -1 <= t <= 1 and s*t >= 0
        left, right = order[lo:mid], order[mid:hi]
        for (x, y), z in product(combinations(left, 2), right):
            add(x, y, z, s)
        for x, (y, z) in product(left, combinations(right, 2)):
            add(x, y, z, t)
        expand(lo, mid)
        expand(mid, hi)

    expand(0, 7)
    assert not any(code[cursor:]) and len(terms) == 35
    return [terms[t] for t in TRIPLES]


def verify(word, proof):
    assert len(word) == 35 and set(word) <= set("012")
    total = [0]*35
    mass = 0
    for k, code in proof:
        assert type(k) is int and k > 0
        mass += k
        for i, v in enumerate(row(code)):
            total[i] += k*v
    assert mass > 0 and total == [mass*(int(x)-1) for x in word]


def audit(root, new):
    words = read(root/"seven-spatial-cuts"/"remaining.json.gz")["ternary"]
    old = read(root/"signed-arc-mixtures"/"additional.json.gz")["ternary"]
    assert len(words) == len(old) == len(new) == 22129
    assert old.count(None) == 21590
    sizes = Counter()
    for word, previous, proof in zip(words, old, new):
        if proof is not None:
            assert previous is None
            verify(word, proof)
            sizes[len(proof)] += 1
    print("Witness sizes", sorted(sizes.items()))
    print("Verified", sum(sizes.values()), "remaining", 21590-sum(sizes.values()))
    return sizes


if __name__ == "__main__":
    sizes = audit(HERE.parent, read(HERE/"mixtures.json.gz"))
    assert sum(sizes.values()) == 4952
