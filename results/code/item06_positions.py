"""Classify the actual added edge before passing to any congruence class.
Run with assertions enabled. Counts are of ordered (tuple, added cell)
pairs, without dividing by the end swap.
"""
from collections import Counter
from item06_claimC import H, canon, nbrs
from item06_extracell import A3, area, tuples
from item05_bk import edge_class

if not __debug__:
    raise RuntimeError("enable assertions")


def reverse(m, cell):
    x,y,s = cell
    p = m//2
    return (p-x-y-s,y,s) if m%2 else (p-1-x,-y,1-s)


def bump(t, j):
    return (j//2,1,0) if j%2 else (j//2,-1,1)


def outside(t, i):
    """The outside cell at index 2i of the right outer arm of an odd row."""
    return (t[0]//2+i,-i,1)


def placement(t, c):
    m,a,b,r,s = t
    cells = H(*t)
    base, = set(nbrs(c)) & set(cells)
    k = edge_class(base,c)
    pos = cells.index(base)
    if pos < m and k == 1:
        if pos in (0,1,m-2,m-1):
            return 'arm'
        if m%2 and b == s == 0 and pos%2:
            return 'U'
        if not m%2 and a == s == 0 and not pos%2:
            return 'B'
    if pos == 0 and k == 2:
        if b == 0:
            return 'ii'
        if m%2 and b == 1 and s == 0 and a%2:
            target = (m+1,0,a,r,0)
            assert canon(cells+[c]) == canon(H(*target)+[bump(target,2)])
            return 'iv0'
    if not m <= pos < m+a+b:
        return None
    inner = pos >= m+a
    i = pos-m+1-(a if inner else 0)
    length = b if inner else a
    if i == length and k == (1 if i%2 == 0 else 2 if inner else 3):
        return 'arm' if k == 1 else 'i'
    assert k == (3 if inner else 2)
    if not inner and m%2 and b == 1 and s == 0 and a%2 and i%2 == 0:
        return 'iv'
    if inner and a == r == 0 and s == 1 and i == b and (m,b) in (
            (6,5),(6,7),(8,5),(8,7)):
        target = (b+2,1,0,m-3,1)
        assert canon(cells+[c]) == canon(H(*target)+[outside(target,(m-4)//2)])
        return 'v'
    if r or s or length < 2 or i < length-1:
        return None
    if inner:
        if m%2 or (i == b and b%2 == 0 and a%2) or (i < b and b%2):
            return None
        tail = (m-3,a+1)
        row = b+2
    else:
        if b < 2 or b%2 or (i == a and a%2 and not m%2) or (i < a and not a%2):
            return None
        tail = (b-1,m-2)
        row = a+3
    u = int(i == length)
    assert canon(cells+[c]) == canon(H(row,u,1-u,*tail))
    return 'iii'


def check(n):
    counts = Counter()
    missing = []
    for t in tuples(n-1):
        m,a,b,r,s = t
        other = (m,r,s,a,b)
        cells = H(*t)
        assert len(set(cells)) == n-1
        assert {reverse(m,z) for z in cells} == set(H(*other))
        for c in sorted({q for p in cells for q in nbrs(p)}-set(cells)):
            if area(cells+[c]) != A3(n):
                continue
            kind = placement(t,c) or placement(other,reverse(m,c))
            if not kind:
                missing.append((t,c))
            counts[kind] += 1
    print(n, sum(counts.values()), *(counts[k] for k in labels),flush=True)
    assert not missing, missing


labels = ('arm','U','B','i','ii','iii','iv0','iv','v')
if __name__ == '__main__':
    print('N total',*labels)
    for n in range(12,18):
        check(n)
