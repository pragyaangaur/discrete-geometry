"""Run with Python 3 and assertions enabled."""
from pathlib import Path
from itertools import combinations,permutations
from functools import lru_cache
from collections import Counter,defaultdict
from fractions import Fraction
import gzip,json
if not __debug__:raise RuntimeError('Assertions required.')
root=Path(__file__).resolve().parent
V=tuple(range(7))
triples=list(combinations(V,3))
labels=(0,1,2,3,4,5,6,7,6,5,4,3,2,1)
edges={tuple(sorted(e)) for e in zip(labels,labels[1:]+labels[:1])}

@lru_cache(None)
def triangulate(a,b):
    # A result consists of the set of new edges (including the base
    # for proper nontrivial subproblems) and the oriented triangles.
    if a+1==b:return [(frozenset(),())]
    x,y=labels[a],labels[b]
    base=tuple(sorted((x,y)))
    if x==y:return []
    if (a,b)!=(0,13) and base in edges:return []
    initial=frozenset() if (a,b)==(0,13) else frozenset([base])
    out=[]
    for j in range(a+1,b):
        z=labels[j]
        if z in (x,y):continue
        for l,f in triangulate(a,j):
            for r,g in triangulate(j,b):
                if l&r or initial&(l|r):continue
                out.append((initial|l|r,((x,z,y),)+f+g))
    return out

def surface(f):
    return tuple(sorted(tuple(sorted(t)) for t in f))

def orient(t):
    return (-1)**sum(a>b for a,b in combinations(t,2))

def coefficients(f):
    a=[0]*35
    for t in f:
        x,y,z=sorted(t)
        for h,(i,j,k) in enumerate(triples):
            if i<x<=j<y<=k<z:a[h]+=orient(t)
    assert max(map(abs,a))==1
    return tuple(a)

def enumeration():
    raw=triangulate(0,13)
    assert len(raw)==10320
    info=Counter()
    pool={}
    for diag,f in raw:
        assert len(diag)==11 and len(f)==12
        tag=surface(f)
        assert len(set(tag))==12
        info[tag]+=1
        if (0,7) in diag:continue
        inv=surface([tuple(7-x for x in t) for t in f])
        pool.setdefault(min(tag,inv),f)
    assert set(info.values())=={2} and len(info)==5160
    assert len(pool)==1391
    return list(map(coefficients,(pool[t] for t in sorted(pool))))

def enc(t):return sum(32**i for i in t)
def mono(k):return {enc(t):1 for t in combinations(V,k)}
def mul(*args):
    h={0:1}
    for factor in args:
        out=defaultdict(int)
        for t,v in h.items():
            if v:
                for u,c in factor.items():out[t+u]+=v*c
        h=out
    return h
def add(*terms):
    out=Counter()
    for k,h in terms:
        for t,c in h.items():out[t]+=k*c
    return {t:v for t,v in out.items() if v}
S,E=mono(1),mono(3)
B=mul(S,mono(5))
C=mul(S,S,mono(7))

def link(c,x):
    R={enc(t):1 for t in triples if not c[t]}
    K={}
    if x==7:
        M=S
        for i,j in combinations(V,2):
            K[i,j]={enc((a,)):c[a,i,j] for a in V if c[a,i,j]}
    else:
        assert x in V
        M={enc((x,)):1}
        for i,j in combinations(V,2):K[i,j]={enc((x,)):c[x,i,j]}
    @lru_cache(None)
    def pf(t):
        if not t:return {0:1}
        return add(*[((-1)**(k+1),mul(K[t[0],t[k]],pf(t[1:k]+t[k+1:]))) for k in range(1,len(t))])
    def minors(k):
        return add(*[(1,mul({enc(t):1},pf(t),pf(t))) for t in combinations(V,k)])
    # Use M^2 times the condition. Divide the order-six numerator by M.
    P=minors(4)
    q=Counter(minors(6))
    Q={}
    while q:
        t=max(q)
        if q[t]:
            a=q[t]
            assert t>=max(M)
            u=t-max(M)
            Q[u]=a
            for z in M:q[z+u]-=a
        assert q.pop(t)==0
    if x!=7:
        shift=2*enc([x])
        P={k-shift:v for k,v in P.items()}
        Q={k-shift:v for k,v in Q.items()}
        M={0:1}
    A=add((1,mul(R,E,M,M)),(1,P),(-1,mul(B,M,M)))
    D=add((1,mul(B,R,M,M)),(1,Q),(-1,mul(C,M,M)))
    return add((6,mul(A,E)),(-6,D),(-1,{k:v for k,v in D.items() if v>0}))

def check_squares(h,scale,rows):
    assert type(scale)==int and scale>0
    d=Counter({t:scale*v for t,v in h.items()})
    for a,b,k in rows:
        assert type(k)==int and k>0 and a in h and b in h
        assert all((a//32**i%32+b//32**i%32)%2==0 for i in V)
        d[a]-=k
        d[b]-=k
        d[(a+b)//2]+=2*k
    assert min(d.values(),default=0)>=0

def check(i,c0,row):
    mode=row[0]
    if mode==8:
        R={enc(t):1 for t,v in zip(triples,c0) if not v}
        h=add((6,mul(R,E)),(-7,B))
        assert min(h.values(),default=0)>=0
    elif mode==9:
        verify_cubic(c0,row[1])
    else:
        c=defaultdict(int)
        for t,v in zip(triples,c0):
            for q in permutations(t):c[q]=orient(q)*v
        check_squares(link(c,mode),*row[1:])

def exp(n):
    assert type(n)==int and 0<=n<32**7
    powers=tuple(n//32**i%32 for i in V)
    assert sum(powers)==19
    return powers


def polynomial(c0):
    c=defaultdict(int)
    for t,a,b in zip(triples,[0]*35,c0):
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

def verify_cubic(c0,data):
    poly=polynomial(c0)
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


def run():
    forms=enumeration()
    with gzip.open(root/'cert.json.gz','rt') as f:data=json.load(f)
    assert len(data)==len(forms)
    counts=Counter()
    for i,(c,row) in enumerate(zip(forms,data)):
        check(i,c,row)
        counts[row[0]]+=1
        if (i+1)%100==0:print(i+1,'of',len(forms),flush=True)
    print('1391 classes verified',dict(counts))
if __name__=='__main__':run()
