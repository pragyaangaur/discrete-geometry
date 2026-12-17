"""Verify the trace certificates and propagate the disk dependencies."""

import gzip
import json
import sys
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path

here = Path(__file__).resolve().parent
base = here.parent / "eight-step-disks"
sys.path.insert(0, str(base))
from reduction import canon, triangulations, charts, link
from verify import E, I, blade, ctx, invariants, mul, squares, strip, test, triples, w

if not __debug__:
    raise RuntimeError("Enable assertions")


def ratio():
    x, r, t = w[:3]
    h = 27*(1+r)
    q = x*x*(9+x)*r
    a = (2*t+10*x*(1+t))*h+25*q*(1+t)
    b = (t**2+25*x*t*(1+t))*h+250*q*(1+t)**2
    z = (1+5*x)**2*(90*a*a*(1+t)-121*(1+x)*t*b*h)
    assert len(z) == 75 and min(z.coeffs()) == 174231


def certificate(word):
    f = dict(zip(triples, (int(x)-1 for x in word), strict=True))
    # Collapse triples meeting the block according to their exterior indices.
    by_tail = {}
    for key, c in f.items():
        tail = tuple(i for i in key if i >= 3)
        assert abs(c) <= 1 and by_tail.setdefault(tail, c) == c
    form = {blade(tuple(range(3-len(k)))+k): c
            for k, c in by_tail.items() if k and c}
    p, g = w[:2]
    u = sum(w[3:])
    def e(k):
        return sum(prod(t) for t in combinations(w[3:], k))
    E = e(3)+p*e(2)+g*u
    B = (p+u)*(e(5)+p*e(4)+g*e(3))
    C = (p+u)**2*g*e(5)
    def change(z):
        assert all(i >= j and not k for (i,j,k,*_), v in z.terms())
        return ctx.from_dict({(i-j,j,*r): v for (i,j,*r),v in z.terms()})
    N,D,cube,norm = map(change, invariants(form,w))
    m = E-N
    assert all(v >= 0 for v in m.coeffs())
    P = D+E*m-B
    pos = ctx.from_dict({k:v for k,v in P.terms() if v > 0})
    H = 27*E*(216*(E*P+C-m*B)-72*cube)-522*E*norm-7128*B*pos
    rows = [{} for _ in range(int(H.degrees()[1])+1)]
    for (i,j,*r),v in H.terms():
        rows[int(j)][(i,0,*r)] = v
    return sum(ctx.from_dict(row)*(p**2*g*(9*u+p))**i*
               (27*u*(1+g))**(len(rows)-1-i) for i,row in enumerate(rows))


def move(word):
    c = dict(zip(triples, word, strict=True))
    for first in (0,4,5):
        order = list(range(first,first+3)) + [i for i in I if not first<=i<first+3]
        digits = []
        group = {}
        for t in triples:
            perm = [order[i] for i in t]
            value = (int(c[tuple(sorted(perm))])-1)*(-1)**sum(i>j for i,j in combinations(perm,2))
            key = tuple(i for i in t if i>=3)
            if group.setdefault(key,value)!=value:
                break
            digits.append(str(1+value))
        else:
            return first, "".join(digits)
    raise ValueError(word)


def main():
    ratio()
    with gzip.open(base / "disks.json.gz") as stream:
        data = json.load(stream)
    old = set((here.parent / "axial-trace" / "remaining.txt").read_text().split())
    cases = (here / "cases.txt").read_text().split()
    assert len(old)==27 and len(set(cases))==len(cases)==14 and set(cases)<=old
    for word in cases:
        first, moved = move(word)
        z = certificate(moved)
        print(first,len(z),squares(z))
    import sectors
    assert sectors.word in old-set(cases)
    sectors.verify()
    remaining = old-set(cases)-{sectors.word}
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


    assert result == (12,20,23351)
    print(result)


if __name__ == "__main__":
    main()
