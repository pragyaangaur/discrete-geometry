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

def polynomial(pair,S):
    i,j=pair
    c={t:b-a for t,a,b in zip(triples,forms[i],forms[j])}
    assert all(abs(v)<=1 for v in c.values())
    R=Counter(t for t in triples if c[t]==0)
    M=Counter((i,) for i in S)
    K={}
    for a,b in combinations(V,2):
        K[a,b]={(x,):orient((x,a,b))*c[tuple(sorted((x,a,b)))] for x in S if x!=a and x!=b}
    def pf(t):
        if not t:return Counter({():1})
        acc=Counter()
        for k in range(1,len(t)):
            part=mul(K[t[0],t[k]],pf(t[1:k]+t[k+1:]))
            if k%2:acc.update(part)
            else:acc.subtract(part)
        return Counter({t:n for t,n in acc.items() if n})

    def minors(k):
        acc=Counter()
        for t in combinations(V,k):
            v=pf(t)
            acc.update(mul({t:1},mul(v,v)))
        return acc
    P=minors(4)
    # Keep a common denominator M^3 for both expressions.
    Q=minors(6)
    M3=mul(mul(M,M),M)
    A=mul(R,E)
    A.subtract(B)
    A=mul(A,M3)
    A.update(mul(P,M))
    D=mul(B,R)
    D.subtract(C)
    D=mul(D,M3)
    D.update(Q)
    h=mul(A,E)
    return {t:5*h[t]-5*D[t]-max(0,D[t]) for t in h.keys()|D.keys()}

def check(p,S,terms):
    assert p in pairs and S and all(type(x)==int and x in V for x in S)
    assert len(S)==len(set(S))
    H=Counter(polynomial(p,S))
    for a,b,k in terms:
        assert len(a)==len(b)==11 and type(k)==int and k>0
        assert all(type(v)==int and v in V for v in a+b)
        q=sorted(a+b)
        assert q[::2]==q[1::2]
        for x in S:
            H[tuple(sorted(a+[x]))]-=k
            H[tuple(sorted(b+[x]))]-=k
            H[tuple(sorted(q[::2]+[x]))]+=2*k
    assert min(H.values())>=0,p

def run():
    source=root.parent/'seven-step-link-estimates'/'classes.json'
    todo=set(map(tuple,json.loads(source.read_text())))
    assert len(todo)==58
    data=json.loads((root/'cert.json').read_text())
    assert len(data)==6
    for p,S,terms in data:
        check(tuple(p),S,terms)
        todo.remove(tuple(p))
    ids={tuple(sorted(t)):i for i,t in enumerate(disks)}
    rev=[ids[tuple(sorted(tuple(7-x for x in t[::-1]) for t in fs))] for fs in disks]
    expanded=todo|{tuple(sorted((rev[i],rev[j]),reverse=True)) for i,j in todo}
    print(len(data),'certificates,',len(todo),'remaining classes covering',len(expanded),'pairs.')
    assert sorted(todo)==list(map(tuple,json.loads((root/'classes.json').read_text())))
if __name__=='__main__':run()
