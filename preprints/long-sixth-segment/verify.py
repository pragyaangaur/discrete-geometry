"""Exact coefficient checks for one long spatial segment. No dependencies."""
from itertools import combinations, product
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
indices=range(5)
pairs=list(combinations(indices,2))
full=(1,)*10


def triang(v):
    if len(v)<=2:
        yield []
        return
    for k in range(1,len(v)-1):
        for a,b in product(triang(v[:k+1]),triang(v[k:])):
            yield [(v[0],v[k],v[-1])]+a+b
def cases(h):
    # base chain steps 0..h-1, top steps h..4, all planar directions sorted.
    # planar chain increasing turns, CCW. bottom triangles reverse orientation
    # for a CCW edge u the third point at top maximizes det(q,u)
    # for bottom chain edges choose top first, bottom closing edge top last
    # for top chain edges bottom last, top closing edge bottom first
    A=list(range(h+1)); B=list(range(h+1,7))
    side=[]
    if len(A)>1:
        side += [(i,i+1,B[0]) for i in A[:-1]]+[(A[-1],0,B[-1])]
    if len(B)>1:
        side += [(i+1,i,A[-1]) for i in B[:-1]]+[(B[0],B[-1],A[0])]
    for a,b in product(triang(A),triang(B)):
        F=[t[::-1] for t in a]+b+side
        assert len(F)==10
        edges=[(u,v) for i,j,k in F for u,v in ((i,j),(j,k),(k,i))]
        assert len(set(edges))==30 and all((v,u) in edges for u,v in edges)
        for s,t in product(A,B):
            v=[[0]*6 for _ in range(7)]
            for i in A:
                for j in A[:-1]:v[i][j]=int(i>j)-int(s>j)
            for i in B:
                v[i][-1]=1
                for j in B[:-1]:v[i][j-1]=int(i>j)-int(t>j)
            def minor(a,b,c,i,j,k):
                x,y,z=v[a],v[b],v[c]
                return x[i]*(y[j]*z[k]-y[k]*z[j])+x[j]*(y[k]*z[i]-y[i]*z[k])+x[k]*(y[i]*z[j]-y[j]*z[i])
            C={I:sum(minor(*f,*I) for f in F) for I in combinations(range(6),3)}
            assert all(C[i,j,5]==1 for i,j in combinations(range(5),2)),(h,C)
            yield C
def reduced(C):
    # Hodge with checkerboard signs to recover all-positive five subarray
    return tuple(C[tuple(k for k in range(5) if k not in (i,j))] for i,j in combinations(range(5),2))

# Tuple exponents. Negative coefficients must be retained until the final comparison.
class Poly(dict):
    def __add__(self,other):
        z=Poly(self)
        for mon,c in other.items():
            z[mon]=z.get(mon,0)+c
        return z
    def __sub__(self,other):
        return self+other*(-1)
    def __mul__(self,other):
        if isinstance(other,int):
            return Poly({m:c*other for m,c in self.items() if c*other})
        z=defaultdict(int)
        for m,c in self.items():
            if c:
                for n,b in other.items():
                    if b:z[tuple(i+j for i,j in zip(m,n))]+=c*b
        return Poly(z)

def mon(S):
    return Poly({tuple(int(i in S) for i in indices):1})

def elem(j):
    return sum((mon(S) for S in combinations(indices,j)),Poly())

a,d,f=elem(1),elem(3),elem(5)
w=[mon([i]) for i in indices]

def terms(c):
    p,q,r=Poly(),Poly(),Poly()
    for i in indices:
        A,B=Poly(),Poly()
        for (j,k),x in zip(pairs,c):
            if i in (j,k):continue
            u,v,z=sorted((i,j,k))
            t=w[u]*(-1)**(v+z-1)-w[v]*(-1)**(u+z-1)+w[z]*(-1)**(u+v-1)
            s=(-1)**(j<i<k)*x
            A=A+mon([j,k])*s
            B=B+t*s
        p=p+w[i]*A*A
        q=q+A*B
        r=r+mon([j for j in indices if j!=i])*B*B
    return p,q,r

def squares():
    # Allow relabelings of the exceptional square, checking every subtraction.
    from itertools import permutations
    for i,j,k,l,m in permutations(indices):
        if l<k:continue
        t=w[k]+w[l]
        s=w[k]*w[l]-w[j]*w[m]
        yield w[i]*w[i]*w[i]*w[j]*w[j]*t*t*s*s

def positive(p):
    return min(p.values())>=0 and max(p.values())>0


def verify():
    base=terms(full)
    ss=list(squares())
    cyclic={tuple(sign*(-1 if i<s<=j else 1) for i,j in pairs)
            for s in range(6) for sign in (-1,1)}
    table=[]
    for h in range(6):
        counts=[0,0,0]
        for C in cases(h):
            c=reduced(C)
            if c in cyclic:
                counts[0]+=1
                continue
            P,Q,R=[u-v for u,v in zip(base,terms(c))]
            U=d*P-f*Q*2
            V=R-a*P
            tests=[d*U*k+f*V*10 for k in (9,10)]
            assert all(sum(m)==11 for t in tests for m in t)
            if all(map(positive,tests)):
                counts[1]+=1
            else:
                assert any(all(positive(t-s*k) for k,t in zip((9,10),tests)) for s in ss), (h,c)
                counts[2]+=1
        table.append(counts)
        print(h,counts)
    assert table==[[2,82,0],[2,46,2],[1,23,0],[1,23,0],[2,46,2],[2,82,0]]
    print('cyclic, direct, square:',list(map(sum,zip(*table))))

if __name__=='__main__':verify()
