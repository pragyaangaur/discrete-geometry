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
# Digit i (base 32) holds the exponent of weight i. Total degree at most 19.
def enc(t):
    return sum(32**i for i in t)
def exp(n):
    assert type(n)==int and 0<=n<32**7
    powers=tuple(n//32**i%32 for i in V)
    assert sum(powers)==19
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
    assert len(m)<35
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
    # Compute -K diag(w) K diag(w) K by direct signed path expansion.
    def entry(i,j):
        if i==j:return {}
        if i<j:return K[i,j]
        return add((-1,K[j,i]))
    cube={}
    for i,j in K:
        parts=[]
        for k in V:
            for l in V:
                if i==k or k==l or l==j:continue
                parts.append((-1,mul({enc((k,l)):1},entry(i,k),entry(k,l),entry(l,j))))
        cube[i,j]=add(*parts)
    f=[add(*[(c[x,i,j],mul({enc((i,j)):1},cube[i,j])) for i,j in K]) for x in V]
    dot=add(*[(1,mul({enc([x]):1},f[x])) for x in V])
    W=add((1,mul(S,add(*[(1,mul({enc([x]):1},f[x],f[x])) for x in V]))),(-1,mul(dot,dot)))
    L=add((1,mul(S,R)),(1,m))
    A=add((1,mul(S,L,E)),(1,P),(-1,mul(S,S,B)))
    D=add((1,mul(S,L,B)),(1,Q),(-1,mul(S,S,C)))
    assert min(A.values())>=0
    T=add((1,mul(S,E)),(-7,m))
    G=add((6,mul(A,E,E)),(-7,mul(A,B)),(-6,mul(D,E)))
    # Six times the polynomial printed in the paper.
    return add((216,mul(G,T,S)),(-1764,mul(W,E)),(-2058,mul(P,m,B,S)))

def verify(pair,data):
    poly=polynomial(pair)
    masses=Counter()
    used=Counter()
    moments=defaultdict(lambda:[0]*7)
    for t,u,a,b in data:
        assert type(a)==type(b)==int and min(a,b)>0
        assert poly[t]<0<poly[u]
        q=Fraction(a,b)
        masses[t]+=q
        used[u]+=q
        for k,(x,y) in enumerate(zip(exp(t),exp(u))):
            moments[t][k]+=q*(y-x)
    assert all(not any(v) for v in moments.values())
    assert all(used[u]<=poly[u] for u in used)
    assert masses==Counter({t:-v for t,v in poly.items() if v<0})
    print(pair,len(masses),'negative monomials,',len(data),'allocations',flush=True)

def run():
    import gzip
    source=root.parent/'exponent-allocations'/'classes.json'
    todo=set(map(tuple,json.loads(source.read_text())))
    assert len(todo)==32 and todo<=pairs
    with gzip.open(root/'cert.json.gz','rt') as f:data=json.load(f)
    for p,rows in data:
        todo.remove(tuple(p))
        verify(tuple(p),rows)
    assert not todo
    print('All 32 residual classes verified.')
if __name__=='__main__':run()
