"""Verify the cut reduction using integers, with no external dependencies."""
import json
from pathlib import Path
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
if not __debug__:
    raise RuntimeError("Enable assertions.")
E=range(6)
def ori(t):
    a,b,c=t
    return min((a,b,c),(b,c,a),(c,a,b))
def sphere_key(F):
    return min(tuple(sorted(ori(t) for t in G)) for G in (F,[x[::-1] for x in F]))
def spheres():
    A={sphere_key([(0,1,2),(0,2,3),(0,3,1),(1,3,2)])}
    for n in range(4,8):
        stack=list(A)
        while stack:
            F=stack.pop()
            D={(a,b):c for f in F for a,b,c in [f,f[1:]+f[:1],f[2:]+f[:2]]}
            for (a,b),c in D.items():
                d=D[b,a]
                if a>b or (c,d) in D:continue
                G=sphere_key(list(set(F)-{ori((a,b,c)),ori((b,a,d))})+[(c,d,b),(d,c,a)])
                if G not in A: stack.append(G);A.add(G)
        # Closure under adjacent transpositions permits any insertion label.
        for F in A:
            for j in range(n-1):
                swap={j:j+1,j+1:j}
                assert sphere_key([tuple(swap.get(i,i) for i in f) for f in F]) in A
            for V in combinations(range(7),n):
                yield tuple(tuple(V[i] for i in f) for f in F)
        if n==7:break
        A={sphere_key(list(set(f)-{(a,b,c)})+[(a,b,n),(b,c,n),(c,a,n)]) for f in A for a,b,c in f}


def trees():
    def rooted(t,i,p):
        return '('+''.join(sorted(rooted(t,j,i) for j in t[i] if j!=p))+')'
    d={}
    for p in product(*(range(i) for i in range(1,7))):
        t=[[] for _ in range(7)]
        for i,j in enumerate(p,1):t[i].append(j);t[j].append(i)
        d.setdefault(min(rooted(t,i,None) for i in range(7)),p)
    return list(d.values())
T=list(combinations(range(6),3))
def triple(t,i,j,k):
    a,b,c=t
    return a[i]*(b[j]*c[k]-b[k]*c[j])+a[j]*(b[k]*c[i]-b[i]*c[k])+a[k]*(b[i]*c[j]-b[j]*c[i])

def subtrees(p):
    v=[{i} for i in range(7)]
    for i in range(6,0,-1):v[p[i-1]] |= v[i]
    return v[1:]+[v[0]-u for u in v[1:]]
def graph(F):
    return [sum(1<<f[(f.index(i)+1)%3] for f in F if i in f) for i in range(7)]
def induced(F):
    adj=graph(F)
    nodes=sum(1<<i for i in range(7) if adj[i])
    good=set()
    for x in range(128):
        y=x&nodes
        if not y: continue
        z=y&-y
        while True:
            b=z
            for i in range(7):
                if z>>i&1:z|=adj[i]&y
            if b==z:break
        if y==z:good.add(x)
    return good

def cases():
 A=list(spheres())
 D=[induced(F) for F in A]
 for p in trees():
    need={sum(1<<i for i in s) for s in subtrees(p)}
    G=[F for F,d in zip(A,D) if need<=d]
    v=[[0]*6]
    for i,a in enumerate(p):
        r=v[a].copy();r[i]=1;v.append(r)
    @lru_cache(None)
    def det(f):
        t=[v[i] for i in f]
        return [triple(t,*k) for k in T]
    for F in G:
        c=tuple(map(sum,zip(*(det(f) for f in F))))
        yield p,F,c

def val(S, i, j, k):
    if i == j or i == k or j == k:
        return 0
    return S[T.index(tuple(sorted((i, j, k))))] * (-1) ** ((i > j) + (i > k) + (j > k))



def perm(S, p):
    return tuple(val(S, p[i], p[j], p[k]) for i, j, k in T)


def switch(S, a):
    return tuple(s * a[i] * a[j] * a[k] for s, (i, j, k) in zip(S, T))



@lru_cache(None)
def maps():
    return [(tuple(T.index(tuple(sorted(p[j] for j in I))) for I in T),perm((1,)*20,p)) for p in permutations(E)]
def normalize(c):
    # Sign switches via binary elimination
    basis={}
    row=[]
    for (i,j,k),v in zip(T,c):
        x=(1<<i)+(1<<j)+(1<<k)
        if v:
            while x:
                if x.bit_length() not in basis:
                    basis[x.bit_length()]=(x,v)
                    v=abs(v)
                    break
                y,b=basis[x.bit_length()]
                x^=y
                if b<0:v=-v
        row.append(int(v))
    return tuple(row)
def classes(B):
    for c in sorted(B):
        if c not in B:continue
        yield c
        for pm,s in maps():
            B.discard(normalize(tuple(c[i]*t for i,t in zip(pm,s))))

def positions(p):
    v=[[0]*6]
    for i,j in enumerate(p):
        u=v[j].copy()
        u[i]=1
        v.append(u)
    return v

def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))

def link_signs(F,v):
    L=set()
    for i in range(7):
        nxt={f[(f.index(i)+1)%3]:f[(f.index(i)+2)%3] for f in F if i in f}
        if not nxt:continue
        b=[min(nxt)]
        while len(b)<len(nxt):b.append(nxt[b[-1]])
        assert len(set(b))==len(nxt) and nxt[b[-1]]==b[0]
        for t in combinations(b,3):
            L.add(tuple(-triple([diff(v[x],v[i]) for x in t],*k) for k in T))
    return sorted(L)

def combine(coeff,rows):
    return tuple(sum(a*b for a,b in zip(coeff,col)) for col in zip(*rows))

def constraints(p,F,c):
    v=positions(p)
    A=[tuple(-triple([diff(v[x],v[i]) for x in (j,k,l)],*t) for t in T)
       for i,j,k in F for l in range(7) if l not in (i,j,k)]
    basis=[[int(i==j) for j in E] for i in E]
    G=[[tuple(sum(s*triple([basis[j if h==i else h] for h in t],*I)
                 for s,t in zip(c,T) if i in t) for I in T) for j in E] for i in E]
    for i,j in enumerate(p):
        for x in range(7):
            u=diff(v[x],v[i+1]) if v[x][i] else diff(v[j],v[x])
            if any(u):A.append(combine(u,G[i]))
    for i,j in combinations(E,2):
        for s in (1,-1):
            A.append(combine([1,1,s,s],[G[i][i],G[j][j],G[i][j],G[j][i]]))
    return A+[G[i][i] for i in E]+link_signs(F,v),G

def check(tree,A,G,c,cyclic,stats):
    if isinstance(tree,dict):
        i,j=tree['pair']
        assert i<j and i in E and j in E and len(tree['choices'])==2
        for sign,child in zip((1,-1),tree['choices']):
            extra=[tuple(sign*x for x in row) for row in (G[i][j],G[j][i])]
            check(child,A+extra,G,c,cyclic,stats)
        return
    stats['leaves']+=1
    total=[0]*20
    strict=False
    for n,index in tree:
        assert type(n)==int and n>0
        if type(index)==int:
            assert 0<=index<len(A)
            row=A[index]
        else:
            assert all(type(x)==int for x in index) and tuple(index) in cyclic
            row=diff(c,index)
            strict=True
        total=[x+n*y for x,y in zip(total,row)]
    assert strict and not any(total)

def run():
    B=list(cases())
    D=sorted(k for k in B if max(map(abs,k[-1]))>1)
    assert len(B)==40097 and len(D)==112
    print(len(B),'lists,',len(D),'with a doubled coefficient')
    cyclic={switch(perm((1,)*20,p),a) for p in permutations(E) for a in product((1,-1),repeat=6)}
    assert len(cyclic)==3840
    proofs=json.loads(Path(__file__).with_name('proofs.json').read_text())
    assert len(proofs)==len(D)
    stats=Counter()
    for (p,F,c),proof in zip(D,proofs):
        A,G=constraints(p,F,c)
        check(proof,A,G,c,cyclic,stats)
    print(sum(isinstance(k,dict) for k in proofs),'branching proofs,',stats['leaves'],'leaves')
    C={normalize(c) for p,F,c in B if max(map(abs,c))<=1}
    L=list(classes(C))
    print(len(L),'classes',Counter(sum(map(abs,c)) for c in L))
    assert len(L)==1382
    left=[c for c in L if sum(map(abs,c))<19 and not accepts(c)]
    print('Remaining',len(left),Counter(sum(map(abs,c)) for c in left))
    assert len(left)==118
    assert sorted(left)==[tuple(c) for c in json.loads(Path(__file__).with_name('classes.json').read_text())]
    for c in L:
        n=sum(map(abs,c))
        if n>=19:
            target=normalize((1,)*n+(0,)*(20-n))
            assert any(normalize(perm(c,p))==target for p in permutations(E))



def mon(t):
    return sum(4**i for i in t)

triples=[mon(t) for t in T]
products={(i,j):sum(4**k for k in E)+4**i-4**j for i,j in product(E,repeat=2)}
@lru_cache(None)
def star_bound(mask):
    # Each exponent is at most three, so base four loses no information.
    m=[t for t,x in zip(triples,mask) if not x]
    base=Counter()
    for b in products.values():
        for t in triples:base[b+t]-=9
        for t in m:base[b+t]-=10
    for a in m:
        for t in triples:
            for u in triples:base[a+t+u]+=9
    for i in E:
        R=base.copy()
        for j in E:
            if i==j:continue
            for a,b in ((i,j),(j,i)):
                if all(x for t,x in zip(T,mask) if a in t and b not in t):
                    for u in triples:R[products[a,b]+u]+=9
        if min(R.values())>=0:return True
    return False

def accepts(c):
    return star_bound(tuple(map(abs,c)))

if __name__=='__main__':run()
