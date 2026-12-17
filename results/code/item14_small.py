"""Check Claim C for 6 through 20 cells and Source C-prime for 13 through 20 cells by the recursion after E3.
Run python3 results/code/item14_small.py with assertions enabled.
"""
from collections import defaultdict
from itertools import combinations
from item06_claimC import H, canon, nbrs, verts
from item05_bk import analyse

if not __debug__:
    raise RuntimeError("enable assertions")


def area(cells):
    points = sorted({p for cell in cells for p in verts(cell)})

    def chain(seq):
        hull = []
        for x, y in seq:
            while len(hull) >= 2:
                a, b = hull[-2]
                c, d = hull[-1]
                if (c-a)*(y-b) > (x-a)*(d-b):
                    break
                hull.pop()
            hull.append((x, y))
        return hull[:-1]

    h = chain(points) + chain(reversed(points))
    return sum(a*d-b*c for (a,b),(c,d) in zip(h, h[1:]+h[:1]))


def equality(s):
    n = len(s)
    counts = [0]*3
    for cell in s:
        if cell[2] == 0:
            for i, adj in enumerate(nbrs(cell)):
                counts[i] += adj in s
    if sum(counts) != n-1:
        return False
    a, b, c = counts
    imbalance = sum(1-2*p[2] for p in s)
    potential4 = 4*(n+a*b+a*c+b*c)-(n-1)**2+1-imbalance**2
    return 4*area(s) == potential4


def family(n):
    forms = set()
    for i,j,k,l in combinations(range(n),4):
        s = H(i+4,j-i-1,k-j-1,l-k-1,n-l-1)
        if len(set(s)) == n:
            forms.add(canon(s))
    return forms


def verify():
    levels = defaultdict(dict)
    for s in [{(0,0,0)}, {(0,0,0),(0,0,1)}]:
        levels[len(s)][canon(s)] = s
    current = family(5)
    print("n equality extremal paths tripods four-leaf")
    for n in range(3,21):
        for r in (2,3):
            for s in levels[n-r].values():
                for base in s:
                    for x in nbrs(base):
                        if x in s or set(nbrs(x)) & s != {base}:
                            continue
                        for tips in combinations(set(nbrs(x))-{base}, r-1):
                            u = s | {x,*tips}
                            if equality(u):
                                levels[n][canon(u)] = u
        if n < 6:
            continue
        previous, current = current, family(n)
        ext = 0
        counts = [0]*3
        for key,s in levels[n].items():
            gap = (n*n+10*n+4)//12 - area(s)
            if gap > 1:
                continue
            leaves = [p for p in s if len(set(nbrs(p)) & s) == 1]
            if gap == 0:
                ext += 1
                assert key in current or any(canon(s-{p}) in previous for p in leaves), s
            if n < 13 or len(leaves) > 4 or analyse(s)[1].count(0) < 2:
                continue
            counts[len(leaves)-2] += 1
            assert key in current or any(canon(s-{p}) in previous for p in leaves), s
        print(n, len(levels[n]), ext, *(counts if n >= 13 else ["-"]*3), flush=True)


if __name__ == "__main__":
    verify()
