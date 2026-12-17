"""Reproduce Paper 025's generating function from the catalogue and family counts."""
from collections import Counter
from pathlib import Path
import csv
import sys

if not __debug__:
    raise RuntimeError("enable assertions")


def eventual(n):
    t,r = divmod(n,6)
    return (3*t*t+2*t+5, t*(t+9), 3*t*t+4*t+6,
            3*t*t+27*t+4, t*t+2*t+3, 3*t*t+29*t+14)[r]//2


def multiply(a,b):
    result = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j] += x*y
    return result


def remainder(poly, monic):
    a = list(poly)
    while len(a) >= len(monic):
        i = len(a)-len(monic)
        c = a[-1]
        for j,b in enumerate(monic):
            a[i+j] -= c*b
        assert a.pop() == 0
    return a


def check(path):
    with open(path) as f:
        counts = Counter(int(row['n']) for row in csv.DictReader(f))
    assert all(counts[n] == eventual(n) for n in (15,16,17))
    row = [counts[n] if n < 15 else eventual(n) for n in range(100)]
    d = [1]
    for q in ([1,0,0,-1],[1,0,0,0,0,0,-1],[1,0,0,0,0,0,-1],[1,0,1]):
        d = multiply(d,q)
    expansion = multiply(row,d)
    assert all(v == 0 for v in expansion[32:len(row)])
    p = expansion[:32]
    print('Numerator',p)
    for q in ([-1,1],[1,1],[1,1,1],[1,-1,1],[1,0,1]):
        assert any(remainder(p,q))
        print(q,remainder(p,q))
    assert sum(row[13:73]) == 6284


if __name__ == '__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else
          Path(__file__).resolve().parents[2]/'preprints/polyiamond-row-changes/catalogue.csv')
