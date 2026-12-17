"""Integer checks for two shrinking segments. Run with assertions enabled."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")
def ori(t):
    a,b,c=t
    return min((a,b,c),(b,c,a),(c,a,b))
def normalize(F):
    return min(tuple(sorted(ori(t) for t in G)) for G in (F,[x[::-1] for x in F]))
def spheres():
    A={normalize([(0,1,2),(0,2,3),(0,3,1),(1,3,2)])}
    for n in range(4,8):
        stack=list(A)
        while stack:
            F=stack.pop()
            D={(a,b):c for f in F for a,b,c in [f,f[1:]+f[:1],f[2:]+f[:2]]}
            for (a,b),c in D.items():
                d=D[b,a]
                if a>b or (c,d) in D:continue
                G=normalize(list(set(F)-{ori((a,b,c)),ori((b,a,d))})+[(c,d,b),(d,c,a)])
                if G not in A: stack.append(G);A.add(G)
        # Closure under adjacent transpositions permits any insertion label.
        for F in A:
            for j in range(n-1):
                swap={j:j+1,j+1:j}
                assert normalize([tuple(swap.get(i,i) for i in f) for f in F]) in A
            for V in combinations(range(7),n):
                yield tuple(tuple(V[i] for i in f) for f in F)
        if n==7:break
        A={normalize(list(set(f)-{(a,b,c)})+[(a,b,n),(b,c,n),(c,a,n)]) for f in A for a,b,c in f}

T=list(combinations(range(6),3))
def triple(t,i,j,k):
    a,b,c=t
    return a[i]*(b[j]*c[k]-b[k]*c[j])+a[j]*(b[k]*c[i]-b[i]*c[k])+a[k]*(b[i]*c[j]-b[j]*c[i])

P=list(combinations(range(4),2))
old=[(0,i+1,i) for i in range(1,4)]+[(i-1,i,4) for i in range(1,4)]
goal=tuple(sorted(ori(f) for f in old))
def lists(A,s,t):
    g=[0,1,2,3,4,s,t]
    for F in A:
        z=tuple(sorted(ori(tuple(g[i] for i in f)) for f in F if len({g[i] for i in f})==3))
        if z==goal:yield F
        elif tuple(sorted(ori(f[::-1]) for f in z))==goal:yield [f[::-1] for f in F]

def cyclic(s):
    return tuple((-1 if i<s<=j else 1) for i,j in P)
def path(s,t):
    order=list(range(4));order.insert(t,5);order.insert(s,4)
    v=[[0]*6]
    for i in order:
        z=v[-1][:];z[i]=1;v.append(z)
    g=[sum(x[:4]) for x in v]
    b=[g.index(i) for i in range(5)]
    return [v[i] for i in b+[i for i in range(7) if i not in b]]
def coeffs(s,t,A):
    V=path(s,t)
    @lru_cache(None)
    def coef(f):
        return [triple([V[i] for i in f],*I) for I in T]
    out=Counter()
    for F in lists(A,s,t):
        C=dict(zip(T,map(sum,zip(*(coef(f) for f in F)))))
        assert all(C[I]==1 for I in combinations(range(4),3))
        if all(tuple(C[i,j,k] for i,j in P)==cyclic(h) for h,k in [(s,4),(t,5)]):
            out[tuple(C[i,4,5] for i in range(4))]+=1
    return out

def branches(p):
    V=[[0]*4];sg=[1]
    for i,j in enumerate(p):
        r=V[j][:];r[i]=sg[j]*(-1)**i;sg.append(-sg[j]);V.append(r)
    def sub(i,j):return [a-b for a,b in zip(V[j],V[i])]
    def det(i,j,k,l):return sum(triple([sub(i,j),sub(i,k),sub(i,l)],*t) for t in combinations(range(4),3))
    F=[]
    for i,j,k in combinations(range(5),3):
        z=[det(i,j,k,l) for l in range(5) if l not in (i,j,k)]
        if max(z)<0:F.append((i,j,k))
        if min(z)>0:F.append((i,k,j))
    N=[[sub(i,j)[a]*sub(i,k)[b]-sub(i,j)[b]*sub(i,k)[a] for a,b in P] for i,j,k in F]
    assert len(F)==(4 if p==(0,0,0,0) else 6)
    for i in range(5):
        D=[j for j,t in enumerate(F) if i in t]
        for bits in product(range(2),repeat=4):
            m=dict(zip([j for j in range(5) if j!=i],bits))
            if m[min(m)] or any(m[j]!=m[k] for j,k in enumerate(p,1) if i not in (j,k)):continue
            for B in product(range(2),repeat=len(D)):
                c=tuple(sum(sum(m.get(x,0) for x in f)*N[j][b] for j,f in enumerate(F))+sum(x*N[j][b] for x,j in zip(B,D)) for b in range(6))
                yield c,i,bits,B

indices=range(4)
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

a,d,f=elem(1),elem(3),elem(4)
w=[mon([i]) for i in indices]

def normcross(s,D):
 A=[sum((mon([j,k])*(x*(-1)**(j<i<k)) for (j,k),x in zip(P,cyclic(s)) if i not in (j,k)),Poly()) for i in indices]
 p=sum((w[i]*A[i]*A[i] for i in indices),Poly())
 h=sum((w[i]*A[i] for i in D),Poly())
 return (d*sum((w[i] for i in D),Poly())-f*(sum((-1)**i for i in D)**2))*p-d*h*h

def norm(c):
 z=Counter()
 for i in range(4):
    for (j,k),a in zip(P,c):
     for (r,s),b in zip(P,c):
        if i in (j,k,r,s):continue
        z[tuple(sorted((i,j,k,r,s)))]+=a*b*(-1)**((j<i<k)+(r<i<s))
 return z
full=norm((1,)*6)
def cert(c):
 z=norm(c)
 return max(z[t]-full[t] for t in z),min(z[t]-full[t] for t in z)

def check():
    path_tree=(0,1,2,3)
    for tree,n in [(path_tree,96),((0,0,0,3),104),((0,0,0,0),40)]:
        cases=list(branches(tree))
        assert len(cases)==n
        equal=[]
        for c,i,bits,B in cases:
            hi,lo=cert(c)
            assert hi<=0
            if lo==0:
                assert tree==path_tree
                assert bits==tuple(int(0<i<j) for j in range(5) if i!=j)
                assert c==tuple(x if i else -x for x in cyclic(i))
                if i in (0,4):assert any(B)
                equal.append(i)
        assert equal==(list(range(5)) if tree==path_tree else [])
        print(tree,n,'ties',equal)
    A=list(spheres())
    assert Counter(map(len,A))=={4:35,6:210,8:1365,10:5712}
    for s,t in combinations_with_replacement(range(5),2):
        options={tuple(-1 if s<=i<t else 1 for i in indices)}
        if s==t:
            k=max(1,min(s,3))
            options.add((0,)*4)
            for D in [range(k),range(k,4)]:
                sign=-1 if (s==0 or s==4) and len(D)==1 else 1
                options.add(tuple(sign*int(i in D) for i in indices))
                gap=normcross(s,indices)-normcross(s,D)
                assert min(gap.values())>=0 and max(gap.values())>0
        if (s,t)==(0,4):options.add((0,)*4)
        if (s,t)==(0,1):options.add((0,1,1,1))
        if (s,t)==(3,4):options.add((1,1,1,0))
        assert coeffs(s,t,A)==Counter(options)
        print(s,t,sorted(options))

if __name__=='__main__':
    check()
