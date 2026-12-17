"""Independent certificate checker. Only standard Python integer operations."""
from itertools import combinations, permutations
from functools import lru_cache
from pathlib import Path
from collections import Counter
import gzip,json

if not __debug__:
    raise RuntimeError("Run without -O.")
HERE=Path(__file__).resolve().parent
ARCHIVE=HERE.parent/'seven-spatial-cuts'/'remaining.json.gz'
E=range(7)
T=list(combinations(E,3))
counts=Counter()

def sign(t):
    return (-1)**sum(i>j for i,j in combinations(t,2))

def path(p):
    v=[(0,)*7]
    for i,j in enumerate(p):
        v.append(tuple(int(i==k)+v[j][k] for k in E))
    return v

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

@lru_cache(100000)
def minor(p,t):
    V=path(p)
    if len(t)==4:
        a,b,c,d=t
        x,y,z=[sub(V[i],V[a]) for i in (b,c,d)]
    else:
        x,y,z=[V[i] for i in t]
    return tuple(x[i]*(y[j]*z[k]-y[k]*z[j])+x[j]*(y[k]*z[i]-y[i]*z[k])+
                 x[k]*(y[i]*z[j]-y[j]*z[i]) for i,j,k in T)

def neg(v):
    return tuple(-x for x in v)

def linear(terms):
    u=[0]*35
    for a,v in terms:
        if a:
            for i,x in enumerate(v):u[i]+=a*x
    return tuple(u)

def replace(c,i,j):
    u=[0]*35
    for t,x in zip(T,c):
        if i in t and (i==j or j not in t):
            r=tuple(j if h==i else h for h in t)
            u[T.index(tuple(sorted(r)))]+=x*sign(r)
    return tuple(u)

def constraints(p,F):
    p=tuple(p)
    V=path(p)
    c=linear((1,minor(p,tuple(t))) for t in F)
    assert max(map(abs,c))==2
    G=[[replace(c,i,j) for j in E] for i in E]
    A=set()
    for i,j in enumerate(p):
        for x in range(8):
            if x in (i+1,j):continue
            u=sub(V[x],V[i+1]) if V[x][i] else sub(V[j],V[x])
            A.add(linear(zip(u,G[i])))
    for i,j in combinations(E,2):
        for s in (-1,1):
            A.add(linear([(1,G[i][i]),(1,G[j][j]),(s,G[i][j]),(s,G[j][i])]))
    facets=set()
    for f in F:
        for d in range(8):
            if d not in f:facets.add(neg(minor(p,(*f,d))))
    for a in range(8):
        nxt={}
        for t in F:
            if a in t:
                h=t.index(a)
                nxt[t[(h+1)%3]]=t[(h+2)%3]
        if not nxt:continue
        w=[min(nxt)]
        while len(w)<len(nxt):w.append(nxt[w[-1]])
        assert len(set(w))==len(w) and nxt[w[-1]]==w[0]
        for t in combinations(w,3):facets.add(neg(minor(p,(a,*t))))
    diag=[G[i][i] for i in E]
    return c,G,sorted(A),diag+[sub(c,x) for x in diag]+[c],sorted(facets)

@lru_cache(None)
def signed():
    rows=set()
    switches=[tuple(2 if ((m>>i)+(m>>j)+(m>>k))%2 else 0 for i,j,k in T) for m in range(128)]
    for q in permutations(range(1,7)):
        if q[0]>q[-1]:continue
        rank=(0,)+q
        base=tuple(1+sign(tuple(rank[i] for i in t)) for t in T)
        for mask in switches:rows.add(bytes(a^b for a,b in zip(base,mask)))
    assert len(rows)==46080
    return rows

@lru_cache(None)
def arc(word):
    assert bytes(map(int,word)) in signed()
    return tuple(int(a)-1 for a in word)

def binary(data):
    assert len(data)==25 and all(type(x)==int for x in data)
    p=[abs(x)-1 for x in data[:7]]
    assert sorted(p)==list(E)
    cursor=7
    row=[0]*35
    def visit(a,b):
        nonlocal cursor
        if b-a<=2:return
        q,s,t=data[cursor:cursor+3]
        cursor+=3
        assert a<q<b and s in (-1,0,1) and t in (-1,0,1) and s*t>=0
        for i,j,k in combinations(range(a,b),3):
            if i<q<=k:
                r=p[i],p[j],p[k]
                e=1 if data[i]*data[j]*data[k]>0 else -1
                row[T.index(tuple(sorted(r)))]=sign(r)*e*(s if j<q else t)
        visit(a,q)
        visit(q,b)
    visit(0,7)
    assert not any(data[cursor:])
    return tuple(row)

def verify(p,F,tree):
    c,G,A,H,facets=constraints(p,F)
    def visit(a,node):
        if node[0]!='d':
            i,j,left,right=node
            assert 0<=i<j<7
            counts['splits']+=1
            visit(a+[G[i][j],G[j][i]],left)
            visit(a+[neg(G[i][j]),neg(G[j][i])],right)
            return
        counts['leaves']+=1
        terms=[]
        positive=False
        rows=a+H+facets
        for u,k in node[1]:
            assert type(k)==int and k>0
            if type(u)==int:
                assert 0<=u<len(rows)
                r=rows[u]
                if u>=len(a):
                    positive=True
                    if u>=len(a)+len(H):counts['strict face']+=1
            else:
                if isinstance(u,str):
                    r=sub(c,arc(u))
                    counts['arc']+=1
                else:
                    r=sub(c,binary(u))
                    counts['binary']+=1
                positive=True
            terms.append((k,r))
        assert positive and not any(linear(terms))
    visit(A,tree)

@lru_cache(None)
def relations():
    """Canonical coefficient vectors of the quadratic Pluecker identities."""
    pairs=[(i,j) for i in range(35) for j in range(i,35)]
    rows=set()
    for a in combinations(E,2):
        for b in combinations(E,4):
            q=[0]*630
            for k,x in enumerate(b):
                if x not in a:
                    i=T.index(tuple(sorted(a+(x,))))
                    j=T.index(b[:k]+b[k+1:])
                    q[pairs.index((min(i,j),max(i,j)))]+=(-1)**k*sign(a+(x,))
            if any(q):
                if next(t for t in q if t)<0:q=neg(q)
                rows.add(tuple(q))
    assert len(rows)==210
    return [[(pairs[i],x) for i,x in enumerate(q) if x] for q in sorted(rows)]

def quadratic(p,F,cert):
    c,G,A,H,facets=constraints(p,F)
    rows=H+facets+A
    positive=False
    total=Counter()
    pairs=list(combinations(E,2))
    for u,v,k in cert:
        assert all(type(x)==int for x in (u,v,k))
        if u==-2:
            assert 0<=v<len(relations())
            for pair,x in relations()[v]:total[pair]+=k*x
            continue
        assert k>0
        if u==-1:
            assert 0<=v<21
            i,j=pairs[v]
            a,b=G[i][j],G[j][i]
        else:
            assert 0<=u<=v<len(rows)
            positive |= v<len(H)+len(facets)
            a,b=rows[u],rows[v]
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:total[min(i,j),max(i,j)]+=k*x*y
    assert positive and not any(total.values())


if __name__=='__main__':
    with gzip.open(ARCHIVE,'rt') as f:
        cases=json.load(f)['doubled']
    with gzip.open(HERE/'proofs.json.gz','rt') as f:
        proofs=json.load(f)
    assert len(cases)==len(proofs)==10272
    tally=Counter()
    for (_,p,F),entry in zip(cases,proofs):
        if entry is None:
            tally['remaining']+=1
            continue
        family,t=entry
        if family=='l':
            verify(p,F,t)
            tally['linear']+=1
        else:
            assert family=='q'
            quadratic(p,F,t)
            tally['quadratic']+=1
    print(tally,counts)
    assert tally==dict(linear=9634,quadratic=499,remaining=139)
