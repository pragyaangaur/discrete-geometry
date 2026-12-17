"""Generate the small catalogue using the equality recursion following E3.

Each CSV row represents one free extremal polyiamond. For the cell code
start at (0,0,0) and read a node mask in preorder. Bit k-1 means that
the child across class k is present. Read children in increasing order.
"""
import csv
import sys
from itertools import combinations, permutations
from item06_claimC import H, canon, nbrs
from item06_extracell import A3, tuples
from item05_bk import edge_class
from item14_small import area, equality

if not __debug__:
    raise RuntimeError("enable assertions")


def encode(s):
    adj = {u: [(edge_class(u,v),v) for v in nbrs(u) if v in s] for u in s}
    assert sum(map(len,adj.values())) == 2*len(s)-2
    def walk(u,parent,sigma):
        children = sorted((sigma[k-1],v) for k,v in adj[u] if v != parent)
        return str(sum(1 << k for k,_ in children)) + ''.join(
            walk(v,u,sigma) for _,v in children)
    return min(walk(u,None,sigma) for u in s for sigma in permutations(range(3)))


def decode(code):
    digits = iter(code)
    cells = set()
    def visit(u):
        assert u not in cells
        cells.add(u)
        mask = int(next(digits))
        assert 0 <= mask <= 7
        for v in sorted(nbrs(u),key=lambda v: edge_class(u,v)):
            if mask & (1 << (edge_class(u,v)-1)):
                visit(v)
    visit((0,0,0))
    assert next(digits,None) is None
    return cells


def levels(limit):
    seen = {1:[{(0,0,0)}], 2:[{(0,0,0),(0,0,1)}]}
    for n in range(1,limit+1):
        if n > 2:
            layer = {}
            for r in (2,3):
                for s in seen.get(n-r,[]):
                    for u in s:
                        for v in nbrs(u):
                            if v in s or set(nbrs(v)) & s != {u}:
                                continue
                            for tips in combinations(set(nbrs(v))-{u},r-1):
                                candidate = s | {v,*tips}
                                if equality(candidate):
                                    layer[canon(candidate)] = candidate
            seen[n] = list(layer.values())
        yield n, seen[n]


def catalogue(out):
    table = csv.writer(out,lineterminator='\n')
    table.writerow(['n','hull_area','tree','kind','m','l0','l1','r0','r1','extra_x','extra_y','extra_colour'])
    previous = {}
    for n,layer in levels(17):
        family = {}
        for t in tuples(n):
            cells = H(*t)
            assert len(set(cells)) == n
            family.setdefault(canon(cells),t)
        codes = {}
        members = 0
        for s in layer:
            if area(s) != A3(n):
                continue
            code = encode(s)
            key = canon(s)
            assert code not in codes and canon(decode(code)) == key
            if key in family:
                witness = ['H',*family[key],'','','']
                members += 1
            elif n >= 6:
                bases = sorted({previous[canon(s-{p})] for p in s
                                if len(set(nbrs(p)) & s) == 1 and canon(s-{p}) in previous})
                assert bases, code
                t = bases[0]
                base = H(*t)
                extra = min(c for c in {v for u in base for v in nbrs(u)}-set(base)
                            if canon(base+[c]) == key)
                witness = ['H+1',*t,*extra]
            else:
                witness = ['small']+['']*8
            codes[code] = [n,A3(n),code,*witness]
        previous = family
        for code in sorted(codes):
            table.writerow(codes[code])
        print(n,len(layer),len(codes),members,file=sys.stderr)


if __name__ == '__main__':
    catalogue(sys.stdout)
