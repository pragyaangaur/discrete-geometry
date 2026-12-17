"""Independent exact checker. Python 3, no dependencies, assertions required."""
from itertools import combinations
from pathlib import Path
import json
if not __debug__:raise RuntimeError("Run with assertions enabled.")
root=Path(__file__).resolve().parent
triples=list(combinations(range(7),3))
def triangulate(a,b):
    if b==a+1:
        yield []
    for k in range(a+1,b):
        for L in triangulate(a,k):
            for R in triangulate(k,b):
                yield [(a,k,b)]+L+R
disks=list(triangulate(0,7))
assert len(disks)==132
def diagonals(fs):
    return {e for t in fs for e in combinations(t,2) if e[1]-e[0] not in (1,7)}
edges=list(map(diagonals,disks))
assert all(len(e)==5 for e in edges)
assert len(set(map(frozenset,edges)))==132
pairs={(i,j) for i in range(132) for j in range(i) if not edges[i]&edges[j]}
assert len(pairs)==2436

def orient(v):
    return (-1)**sum(x>y for x,y in combinations(v,2))
def quadruple(v):
    a,b,c,d=sorted(v)
    s=orient(v)
    return tuple(s*int(a<=i<b<=j<c<=k<d) for i,j,k in triples)
def face(t):
    a,b,c=t
    # det(P_a,P_b,P_c) = det(P_a,P_b-P_a,P_c-P_b)
    return [int(i<a<=j<b<=k<c) for i,j,k in triples]
def form(fs):
    return tuple(map(sum,zip(*(face(t) for t in fs))))
forms=list(map(form,disks))
from collections import Counter
from functools import lru_cache

def mul(A,B):
    result=Counter()
    for a,v in A.items():
        for b,u in B.items():
            result[tuple(sorted(a+b))]+=v*u
    return result

V=tuple(range(7))
def elementary(k):
    return Counter(combinations(V,k))
E=elementary(3)
B=mul(elementary(1),elementary(5))
C=mul(mul(elementary(1),elementary(1)),elementary(7))

@lru_cache(None)
def H(pair,x):
    i,j=pair
    c={t:b-a for t,a,b in zip(triples,forms[i],forms[j])}
    assert set(c.values())<={-1,0,1}
    R=Counter(t for t in triples if c[t]==0)
    def pf(s):
        if not s:return 1
        total=0
        for k in range(1,len(s)):
            t=(x,s[0],s[k])
            total+=(-1)**(k+1)*orient(t)*c[tuple(sorted(t))]*pf(s[1:k]+s[k+1:])
        return total
    link=tuple(y for y in V if y!=x)
    P={tuple(sorted((x,x)+s)):pf(s)**2 for s in combinations(link,4)}
    Q={tuple(sorted((x,x,x)+link)):pf(link)**2}
    A=mul(R,E)
    A.update(P)
    A.subtract(B)
    D=mul(B,R)
    D.update(Q)
    D.subtract(C)
    h=mul(E,A)
    return {t:5*h[t]-5*D[t]-max(0,D[t]) for t in h.keys()|D.keys()}

def mon(m):
    assert all(type(v)==int and v in V for v in m)
    return tuple(sorted(m))
def verify(pair,terms,squares):
    assert pair in pairs and terms
    total=Counter()
    for (x,),m,n in terms:
        assert type(n)==int and n>0 and type(x)==int and x in V
        total.update(mul({mon(m):n},H(pair,x)))
    for a,b,n in squares:
        assert type(n)==int and n>0
        both=mon(a+b)
        assert both[::2]==both[1::2]
        total[mon(a)]-=n
        total[mon(b)]-=n
        total[both[::2]]+=2*n
    assert min(total.values())>=0,pair

def run():
    path=root.parent/'seven-step-boundary-cycle'/'classes.json'
    todo=set(map(tuple,json.loads(path.read_text())))
    assert len(todo)==133 and todo<=pairs
    data=json.loads((root/'cert.json').read_text())
    assert len(data)==75
    for p,a,b in data:
        verify(tuple(p),a,b)
        todo.remove(tuple(p))
    ids={tuple(sorted(t)):i for i,t in enumerate(disks)}
    rev=[ids[tuple(sorted(tuple(7-x for x in t[::-1]) for t in fs))] for fs in disks]
    expanded=todo|{tuple(sorted((rev[i],rev[j]),reverse=True)) for i,j in todo}
    print(len(data),'certificates,',len(todo),'remaining classes covering',len(expanded),'pairs.')
    assert sorted(todo)==list(map(tuple,json.loads((root/'classes.json').read_text())))
if __name__=='__main__':run()
