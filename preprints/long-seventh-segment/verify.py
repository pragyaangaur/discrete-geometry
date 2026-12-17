"""Exact coefficient checks for one long spatial segment. No dependencies."""
from itertools import combinations, product
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
indices=range(6)
pairs=list(combinations(indices,2))



def triang(v):
    if len(v)<=2:
        yield []
        return
    for k in range(1,len(v)-1):
        for a,b in product(triang(v[:k+1]),triang(v[k:])):
            yield [(v[0],v[k],v[-1])]+a+b
def cases(h):
    # base chain steps 0..h-1, top steps h..5, all planar directions sorted.
    # planar chain increasing turns, CCW. bottom triangles reverse orientation
    # for a CCW edge u the third point at top maximizes det(q,u)
    # for bottom chain edges choose top first, bottom closing edge top last
    # for top chain edges bottom last, top closing edge bottom first
    A=list(range(h+1)); B=list(range(h+1,8))
    side=[]
    if len(A)>1:
        side += [(i,i+1,B[0]) for i in A[:-1]]+[(A[-1],0,B[-1])]
    if len(B)>1:
        side += [(i+1,i,A[-1]) for i in B[:-1]]+[(B[0],B[-1],A[0])]
    for a,b in product(triang(A),triang(B)):
        F=[t[::-1] for t in a]+b+side
        assert len(F)==12
        edges=[(u,v) for i,j,k in F for u,v in ((i,j),(j,k),(k,i))]
        assert len(set(edges))==36 and all((v,u) in edges for u,v in edges)
        for s,t in product(A,B):
            v=[[0]*7 for _ in range(8)]
            for i in A:
                for j in A[:-1]:v[i][j]=int(i>j)-int(s>j)
            for i in B:
                v[i][-1]=1
                for j in B[:-1]:v[i][j-1]=int(i>j)-int(t>j)
            def minor(a,b,c,i,j,k):
                x,y,z=v[a],v[b],v[c]
                return x[i]*(y[j]*z[k]-y[k]*z[j])+x[j]*(y[k]*z[i]-y[i]*z[k])+x[k]*(y[i]*z[j]-y[j]*z[i])
            C={I:sum(minor(*f,*I) for f in F) for I in combinations(range(7),3)}
            assert all(C[i,j,6]==1 for i,j in combinations(range(6),2)),(h,C)
            yield C
from collections import Counter
T=list(combinations(indices,3))
def arrays():
 for h in range(7):
    for C in cases(h):yield tuple(C[t] for t in T)
def canon(c):
    def get(k,t,I):
        U=tuple((k+t*i)%6 for i in I)
        return c[T.index(tuple(sorted(U)))]*(-1)**sum(a>b for a,b in combinations(U,2))*(-1)**(sum((k+t*i)//6 for i in I)%2)
    return max(tuple(s*get(k,t,I) for I in T) for k in indices for s in (1,-1) for t in (1,-1))

from functools import lru_cache
def mon(t):return sum(16**i for i in t)
d={mon(t):1 for t in pairs}
g={mon(t):1 for t in combinations(indices,4)}
f={mon(indices):1}
def mul(a,b):
 z=defaultdict(int)
 for i,x in a.items():
    if x:
        for j,y in b.items():z[i+j]+=x*y
 return {k:x for k,x in z.items() if x}
def lin(*args):
 z=defaultdict(int)
 for n,p in args:
    for k,x in p.items():z[k]+=n*x
 return {k:x for k,x in z.items() if x}
def parity(t):return (-1)**sum(a>b for a,b in combinations(t,2))
@lru_cache(None)
def terms(c):
 p=[Counter() for _ in range(5)]
 for i in indices:
    A,B,C=Counter(),Counter(),Counter()
    for j,k in pairs:
        if i in [j,k]:continue
        s=parity([i,j,k])*c[T.index(tuple(sorted([i,j,k])))]
        if not s:continue
        others=[h for h in indices if h not in [j,k]]
        A[mon([j,k])]+=s
        for a,b in combinations(others,2):
            B[mon([j,k,a,b])]-=s*parity([j,k,a,b])
        C[mon(indices)]+=s*parity([j,k]+others)
    for l,U in enumerate((C,B,A)):
        for m,V in enumerate((C,B,A)):
            if m>l:continue
            for a,x in mul(U,V).items():p[l+m][a+16**i]+=x*(2 if m<l else 1)
 return p
def tests(c):
 P=[lin((1,a),(-1,b)) for a,b in zip(terms((1,)*20),terms(c))]
 for j in [4,3]:
    for q,u,t in [(j-1,d,1),(j-2,g,-1),(j-3,f,1)]:P[q]=lin((1,P[q]),(t,mul(P[j],u)))
 R=mul(mul(d,d),P[2]);Q=mul(d,P[1])
 return [lin((a*b,R),(5*(a+b),Q),(100,P[0])) for a,b in [(9,9),(9,10),(10,10)]]


def sq(G,a,b,h):
 S={mon([i]):1 for i in G}
 Q={mon(t):1 for t in combinations(G,2)}
 R={mon(t):1 for t in combinations(G,3)}
 f=lin((1,mul(S,Q)),(-1,R),(-1,mul(S,{mon([a,j]):1 for j in b})))
 P=mul(S,f)
 return {k+mon([a]*4+[h]):v for k,v in mul(P,P).items()}
def positive(p):
    return bool(p) and min(p.values())>0
def fits(V,S):
    return all(positive(lin((1,w),(-u,S))) for w,u in zip(V,(81,90,100)))
squares={
    36:[((2,3),4,(0,),5)],
    46:[((1,2),j,(0,),5) for j in (3,4)],
    60:[((3,4),5,(2,),0)],
    77:[((1,2),0,(3,),j) for j in (4,5)],
    78:[((1,2),0,(3,4),5)],
    91:[((1,2,3),0,(4,),5)]
}
for i,j in ((47,46),(82,77),(86,78),(94,91)):squares[i]=squares[j]
def verify(i,c):
    if c==(1,)*20:return 0
    V=tests(c)
    if all(map(positive,V)):return 1
    Z=lin(*((1,sq(*o)) for o in squares[i]))
    assert fits(V,Z),i
    return 1+len(squares[i])
if __name__=='__main__':
    D=Counter(arrays())
    C=Counter()
    for c,n in D.items():C[canon(c)]+=n
    assert (sum(D.values()),len(D),len(C))==(1138,756,124)
    P=Counter();Q=Counter()
    for i,(c,n) in enumerate(sorted(C.items())):
        j=verify(i,c)
        P[j]+=1;Q[j]+=n
    assert P=={0:1,1:113,2:6,3:4}
    assert Q=={0:11,1:1087,2:24,3:16}
    print('classes' ,P,'lists',Q)
