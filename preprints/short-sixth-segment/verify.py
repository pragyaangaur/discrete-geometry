"""Exact coefficient checks for adding a short sixth edge. No dependencies."""
from itertools import combinations, product
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
indices=range(5)
pairs=list(combinations(indices,2))
full=(1,)*10

def assignments():
    faces=[(0,i+1,i) for i in range(1,5)]+[(i-1,i,5) for i in range(1,5)]
    def edge(i,j,k):
        return int(i<=k<j)-int(j<=k<i)
    def area(i,j,k):
        return [edge(i,j,a)*edge(i,k,b)-edge(i,j,b)*edge(i,k,a) for a,b in pairs]
    normals=[area(*t) for t in faces]
    assert all(sum(row)==0 for row in zip(*normals))
    for vertex in range(6):
        incident=[j for j,t in enumerate(faces) if vertex in t]
        for split in ([False,True] if 0<vertex<5 else [False]):
            for choice in product((0,1),repeat=len(incident)):
                multiplicity=[sum(v>vertex for v in face) if split else 0 for face in faces]
                for i,bit in zip(incident,choice):
                    multiplicity[i]+=bit
                coeff=tuple(sum(t*x for t,x in zip(multiplicity,col)) for col in zip(*normals))
                yield vertex,split,coeff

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
    counts=[0,0,0]
    winners=[]
    for vertex,split,c in assignments():
        expected=tuple((-1 if i<vertex<=j else 1) for i,j in pairs)
        if vertex==0:expected=tuple(-v for v in expected)
        if c==expected and (split or vertex in (0,5)):
            winners.append(vertex)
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
            assert any(all(positive(t-s*k) for k,t in zip((9,10),tests)) for s in ss), (vertex,split,c)
            counts[2]+=1
    assert sorted(winners)==list(range(6))
    print('cyclic, direct, square',counts)
    assert counts==[6,152,2]

if __name__=='__main__':verify()
