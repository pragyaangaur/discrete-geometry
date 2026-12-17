"""Check equality in the six-step tests and every short-edge comparison."""
import importlib.util
import json
from pathlib import Path
from collections import Counter
from itertools import combinations,product as cartesian
from fractions import Fraction
from functools import lru_cache

if not __debug__:raise RuntimeError("Enable assertions.")
here=Path(__file__).resolve().parent
six=here.parent/'six-arbitrary-spatial-lengths'
spec=importlib.util.spec_from_file_location('pfaffian',six/'verify.py')
pf=importlib.util.module_from_spec(spec)
spec.loader.exec_module(pf)
hitchin,T,mon,plus,product,lin,E,e,B=pf.hitchin,pf.T,pf.mon,pf.plus,pf.product,pf.lin,pf.E,pf.e,pf.B

def strict():
    C=json.loads((six/'classes.json').read_text())
    S={i:(m,z) for i,m,z in json.loads((six/'direct.json').read_text())}
    assert len(C)==1382
    for i,c in enumerate(C):
        m,z=S.get(i,(0,[]))
        if not z and min(pf.polynomials(c,m).values())<0:m=1
        pf.check(c,(m,z))
        if i==1368:
            assert all(abs(x)==1 for x in c)
            assert any(all(v*a[j]*a[k]*a[l]==1 for v,(j,k,l) in zip(c,T))
                       for a in cartesian((1,-1),repeat=6)) or is_path(c)
        else:
            # The subtracted squares vanish at the all-ones point.
            assert sum(pf.polynomials(c,m).values())>0
    print('1381 strict certificates and one signed path')

def is_path(c):
    from itertools import permutations
    for p in permutations(E):
        signs=[pf.sign(tuple(p[x] for x in t)) for t in T]
        for a in cartesian((1,-1),repeat=6):
            if all(v*a[j]*a[k]*a[l]==x for v,x,(j,k,l) in zip(c,signs,T)):return True
    return False

def sets(n=6):
 T=list(combinations(range(n),2))
 F=[(0,i+1,i) for i in range(1,n)]+[(i-1,i,n) for i in range(1,n)]
 def coeff(i,j,k):
    return [(int(i<=a<j)-int(j<=a<i))*(int(i<=b<k)-int(k<=b<i))-(int(i<=b<j)-int(j<=b<i))*(int(i<=a<k)-int(k<=a<i)) for a,b in T]
 N=[coeff(*t) for t in F]
 for i in range(n+1):
    D=[j for j,t in enumerate(F) if i in t]
    for path in ([False,True] if 0<i<n else [False]):
        for B in cartesian((0,1),repeat=len(D)):
            c=tuple(sum((int(path)*sum(x>i for x in f)+(B[D.index(j)] if j in D else 0))*N[j][b] for j,f in enumerate(F)) for b in range(len(T)))
            yield c,i,path,B
def canonical(c,n=6):
 T=list(combinations(range(n),2))
 def at(i,j):
    return (1 if i<j else -1)*c[T.index(tuple(sorted((i,j))))]
 return max(tuple(s*at((k+a*t)%n,(k+b*t)%n) for a,b in T) for k in range(n) for s in (1,-1) for t in (1,-1))
pairs=list(combinations(E,2))
def partial(t):
    K=hitchin([1]*20)
    D=hitchin([int(u!=t) for u in T])
    z=Counter()
    for i in E:
        for j in E:
            z[tuple(1+int(k==i)-int(k==j) for k in E)]+=K[i][j]*(K[i][j]-D[i][j])
    assert all(x%4==0 and all(a[i]>=1 for i in t) for a,x in z.items() if x)
    return {a:x//4 for a,x in z.items() if x}
der={t:partial(t) for t in T}
@lru_cache(None)
def terms(c):
 P=Counter();Q=Counter();R=Counter()
 for i in E:
    a=Counter();b=Counter()
    for (j,k),v in zip(pairs,c):
        if not v or i in (j,k):continue
        h=v*(-1)**(j<i<k);a[mon((j,k))]+=h
        for m,x in der[tuple(sorted((i,j,k)))].items():b[m]+=h*x
    for m,x in product(a,a).items():P[plus(m,mon([i]))]+=x
    for m,x in product(a,b).items():Q[m]+=x
    for m,x in product(b,b).items():R[plus(m,tuple(-int(r==i) for r in E))]+=x
 return P,Q,R
def tests(c):
 p,q,r=[lin((1,a),(-1,b)) for a,b in zip(terms((1,)*15),terms(c))]
 u=lin((1,product(e,p)),(-2,q))
 v=lin((1,r),(-1,product(B,p)))
 w=product(e,u)
 return [lin((k,w),(10,v)) for k in (9,10)]
def sq(i):
 g=[2,3] if i==79 else [2,3,4]
 a=Counter(mon([j]) for j in g)
 b=Counter(mon(t) for t in combinations(g,2))
 d=Counter(mon([1,j]) for j in E if j>max(g))
 z=lin((1,b),(-1,d))
 t=lin((1,product(a,z)),(-1,{mon(g):1} if i==65 else {}))
 return product({(3,2,0,0,0,0):1},product(t,t))

def run():
    strict()
    S=Counter()
    winners=[]
    for c,s,split,bits in sets():
        x=tuple(-1 if i<s<=j else 1 for i,j in pairs)
        if not s:x=tuple(-v for v in x)
        if c==x and (split or s in (0,6)):winners.append(s)
        S[canonical(c)]+=1
    assert winners==list(range(7))
    assert sum(S.values())==256 and len(S)==87
    assert list(S)[60]==(1,)*15 and S[(1,)*15]==7
    extra=json.loads((here/'squares.json').read_text())
    stats=Counter()
    for i,(c,n) in enumerate(S.items()):
        if i==60:continue
        if i in (65,79):
            assert c==(1,)*(8 if i==65 else 7)+(0,)*(7 if i==65 else 8)
        for k,P in zip((9,10),tests(c)):
            if i in (65,79):P=lin((1,P),(-k,sq(i)))
            for a,b,r,s in extra.get(str(i)+'-'+str(k),[]):
                assert len(a)==len(b)==6 and r>0 and s>0 and min(a+b)>=0
                assert all(x%2==0 for x in plus(a,b))
                mid=tuple(x//2 for x in plus(a,b))
                q=Fraction(r,s)
                P[tuple(a)]-=q
                P[tuple(b)]-=q
                P[mid]+=2*q
            assert min(P.values())>=0 and max(P.values())>0,(i,k)
        stats['block' if i in (65,79) else 'pairs' if i in (82,86) else 'direct']+=n
    assert stats=={'block':4,'pairs':2,'direct':243}
    print('Seven path choices, strict comparisons',stats)

if __name__=='__main__':run()
