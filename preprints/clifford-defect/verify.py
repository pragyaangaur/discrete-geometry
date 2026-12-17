"""Independent expansion in square roots of the seven weights."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from functools import lru_cache
import gzip
import json

from normalcheck import Polynomial, contract, half_square, inner, multiply, verify_normal

if not __debug__:
    raise RuntimeError("Enable assertions.")

indices = range(7)
units = [1 << (5*i) for i in indices]


def elementary(n):
    return Polynomial({2*sum(units[i] for i in t): 1 for t in combinations(indices, n)})


E = elementary(3)
B = elementary(1)*elementary(5)
C = elementary(1).square()*elementary(7)


def divide(p, n):
    assert all(x % n == 0 for x in p.values())
    return Polynomial({k: x//n for k, x in p.items() if x})


def polynomial(word, mode):
    assert len(word) == 35 and set(word) <= set("012")
    form = {frozenset(t): Polynomial({sum(units[i] for i in t): int(d)-1})
            for t, d in zip(combinations(indices, 3), word) if d != "1"}
    norm = inner(form, form)
    missing = E-norm
    links = [contract(form, i) for i in indices]
    q = half_square(form)
    tr = sum((inner(x, y).square() for x, y in product(links, repeat=2)), Polynomial())
    defect = divide(3*norm.square()-tr+2*inner(q, q), 6)
    cube = inner(q, multiply(q, q))
    metric = Polynomial()
    for i in indices:
        for j in range(i+1):
            four = multiply(links[i], links[j], True)
            value = multiply(four, form, True).get(frozenset(indices), Polynomial())
            metric = metric + (1 if i == j else 2)*divide(value, 3).square()
    p = defect+E*missing-B
    positive = Polynomial({k: x for k, x in p.items() if x > 0})
    z = 24*(E*p+C-missing*B)-8*cube-19*metric
    assert mode in (1, 2)
    result = 7*z-24*E*positive if mode == 1 else 6*E*z-168*B*positive
    assert all(not (k & sum(units)) for k, v in result.items() if v)
    return result


@lru_cache(None)
def transfers(k):
    moves = []
    for j in indices:
        for i in range(j):
            if k//units[i] % 32 and k//units[j] % 32:
                d = 2*(units[j]-units[i])
                moves.append((k-d, k+d))
    return moves


def certify(p):
    count = 0
    for k in sorted((k for k, v in p.items() if v < 0), key=lambda k: (p[k], k)):
        while p[k] < 0:
            best = 0
            for u, v in transfers(k):
                available = min(p[u], p[v])
                if available > best:
                    best, left, right = available, u, v
            assert best > 0
            used = min(best, (1-p[k])//2)
            p[k] += 2*used
            p[left] -= used
            p[right] -= used
            count += 1
    assert min(p.values()) >= 0
    return count


def read(path):
    with gzip.open(path, "rt") as f:
        return json.load(f)


def audit(folder, base):
    verify_normal()
    source = read(base / "paired-links/remaining.json.gz")
    words = read(base / "seven-spatial-cuts/remaining.json.gz")["ternary"]
    records = read(folder / "tests.json.gz")
    tests = dict(records)
    assert len(tests) == len(records) == 1297
    assert set(tests) <= {i for j, i in source}
    counts = Counter()
    for i, mode in tests.items():
        counts[mode] += 1
        counts["squares"] += certify(polynomial(words[i], mode))
    print(counts)
    result = [[j, i] for j, i in source if i not in tests]
    assert result == read(folder / "remaining.json.gz")
    assert len(result) == 259 and len({i for j, i in result}) == 173
    print("Verified 259 remaining pairs in 173 classes.")


if __name__ == "__main__":
    folder = Path(__file__).resolve().parent
    audit(folder, folder.parent)
