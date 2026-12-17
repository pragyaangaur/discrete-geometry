"""Check the factorization and the two weight polynomials, then recount pairs."""
import gzip
import json
import sys
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path

here = Path(__file__).resolve().parent
base = here.parent / "eight-step-disks"
sys.path.insert(0,str(base))
from verify import E, I, blade, ctx, invariants, mul, squares, strip, test, triples, w
from reduction import canon, triangulations

if not __debug__:
    raise RuntimeError("Enable assertions")


def check_words():
    words = (here / "cases.txt").read_text().split()
    a,b = words
    F = {blade(t):int(d)-1 for t,d in zip(triples,a,strict=True) if d!="1"}
    r = {1<<i:1 for i in range(7)}
    A = {blade(t):-1 for t in combinations(range(7),2)}
    A.update({blade((j,7)):-1 for j in range(1,6)})
    expected = mul(r,A)
    for j in (5,6):
        expected[blade((3,4,j))] += 1
    assert F == {t:c for t,c in expected.items() if c}
    f = dict(zip(triples,a))
    for t,d in zip(triples,b,strict=True):
        order = [6-i if i!=7 else 7 for i in t]
        flips = sum(i>j for i,j in combinations(order,2))+sum(i!=7 for i in t)
        assert int(d)-1 == (-1)**flips*(int(f[tuple(sorted(order))])-1)
    return words


def polynomial(word):
    form = {blade(t):int(d)-1 for t,d in zip(triples,word) if d!="1"}
    links = [strip(form,i) for i in I]
    diagonal = [mul(mul(z,z),form) for z in links]
    tr = sum(prod(w[i] for i in I if i!=j)*
             sum(w[i]*diagonal[i].get(255^(1<<j),0) for i in I)**2 for j in I)
    norm = invariants(form,w)[3]
    return test(word,2)+E*(10*norm+18*tr)


def main():
    cases = check_words()
    with gzip.open(base / "disks.json.gz") as stream:
        data = json.load(stream)
    old = set((here.parent / "virtual-block" / "remaining.txt").read_text().split())
    assert len(old)==12 and len(set(cases))==2 and set(cases)<=old
    for word in cases:
        z = polynomial(word)
        assert len(z)==17517 and squares(z)==12
        print("Verified",word)
    remaining = old-set(cases)
    assert sorted(remaining)==(here / "remaining.txt").read_text().split()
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
    assert result == (10,18,23355)
    print(result)


if __name__ == "__main__":
    main()
