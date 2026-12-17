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

from fractions import Fraction
from collections import defaultdict
from itertools import permutations

V=tuple(range(7))
# Digit i (base 32) holds the exponent of weight i. Total degree at most 18.
def enc(t):
    return sum(32**i for i in t)
def exp(n):
    assert type(n)==int and 0<=n<32**7
    powers=tuple(n//32**i%32 for i in V)
    assert sum(powers)==18
    return powers

def mul(*args):
    h={0:1}
    for g in args:
        new=defaultdict(int)
        for t,x in h.items():
            if x:
                for u,y in g.items():new[t+u]+=x*y
        h=new
    return h

def add(*terms):
    h=Counter()
    for k,p in terms:
        for t,n in p.items():h[t]+=k*n
    return {t:x for t,x in h.items() if x}

def elem(n):return {enc(t):1 for t in combinations(V,n)}
S,E=elem(1),elem(3)
B,C=mul(S,elem(5)),mul(S,S,elem(7))

def polynomial(pair):
    i,j=pair
    c=defaultdict(int)
    for t,a,b in zip(triples,forms[i],forms[j]):
        assert abs(b-a)<=1
        for q in permutations(t):c[q]=(b-a)*orient(q)
    R={enc(t):1 for t in triples if not c[t]}
    m={}
    for t in combinations(V,4):
        val=sum((-1)**k*c[t[:k]+t[k+1:]] for k in range(4))
        assert abs(val)<=1
        if val:m[enc(t)]=1
    K={(a,b):{enc([x]):c[x,a,b] for x in V if c[x,a,b]} for a,b in combinations(V,2)}
    @lru_cache(None)
    def pf(t):
        if not t:return {0:1}
        return add(*[((-1)**(k+1),mul(K[t[0],t[k]],pf(t[1:k]+t[k+1:]))) for k in range(1,len(t))])
    def minor(k):
        return add(*[(1,mul({enc(t):1},pf(t),pf(t))) for t in combinations(V,k)])
    P=minor(4)
    # Recover Q by division by S. Reduce the leading monomial in base 32 order.
    q=Counter(minor(6))
    Q={}
    while q:
        t=max(q)
        a=q[t]
        if a:
            assert t>=32**6
            u=t-32**6
            Q[u]=a
            for x in S:q[u+x]-=a
        assert q.pop(t)==0
    f=[add(*[(c[x,a,b],mul({enc((a,b)):1},K[a,b])) for a,b in K]) for x in V]
    J=add(*[(1,mul({enc([x]):1},f[x])) for x in V])
    W=add((1,mul(S,add(*[(1,mul({enc([x]):1},f[x],f[x])) for x in V]))),(-1,mul(J,J)))
    L=add((1,mul(S,R)),(1,m))
    A=add((1,mul(S,L,E)),(1,P),(-1,mul(S,S,B)))
    D=add((1,mul(S,L,B)),(1,Q),(-1,mul(S,S,C)))
    T=add((5,mul(S,E)),(-24,m))
    X=add((3,mul(T,A)),(-20,mul(S,E,W)))
    Z=add((3,mul(T,D)),(60,mul(E,m,P)))
    return add((5,mul(E,E,X)),(-5,mul(E,Z)),(-6,mul(B,{t:x for t,x in X.items() if x>0})))

def verify(pair,rows):
    h=Counter(polynomial(pair))
    moments=defaultdict(lambda:[0]*7)
    for t,u,a,b in rows:
        assert type(a)==type(b)==int and a>0 and b>0
        v=Fraction(a,b)
        h[t]+=v
        h[u]-=v
        for i,(s,r) in enumerate(zip(exp(t),exp(u))):moments[t][i]+=v*(r-s)
    assert all(not any(v) for v in moments.values())
    assert min(h.values())>=0
    print(pair,len(rows),'positive transports checked')

def run():
    source=root.parent/'rotated-link-comparison'/'classes.json'
    todo=set(map(tuple,json.loads(source.read_text())))
    assert len(todo)==52
    import gzip
    with gzip.open(root/'cert.json.gz','rt') as f:data=json.load(f)
    assert len(data)==7
    for p,rows in data:
        verify(tuple(p),rows)
        todo.remove(tuple(p))
    assert len(todo)==45
    for i,j in todo:
        gaps=[t for t,a,b in zip(triples,forms[i],forms[j]) if a==b]
        assert any(all(not set(t)<=set(s) for t in gaps) for s in combinations(V,5))
    ids={tuple(sorted(t)):i for i,t in enumerate(disks)}
    rev=[ids[tuple(sorted(tuple(7-x for x in t[::-1]) for t in fs))] for fs in disks]
    expanded=todo|{tuple(sorted((rev[i],rev[j]),reverse=True)) for i,j in todo}
    assert len(expanded)==87
    print(len(data),'certificates,',len(todo),'remaining classes covering',len(expanded),'pairs.')
    assert sorted(todo)==list(map(tuple,json.loads((root/'classes.json').read_text())))
if __name__=='__main__':run()
