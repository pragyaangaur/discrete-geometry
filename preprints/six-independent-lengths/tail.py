"""One arbitrary weight and five comparable weights. Run next to verify.py."""
from verify import E,T,reps,perm,canon,table,upper
from itertools import product,combinations
from math import isqrt,prod
from functools import lru_cache
from collections import Counter

# The same deletion families as verify.py, including their Hodge duals.
if not __debug__:raise RuntimeError('Enable assertions')
def needed(cls):
    S=reps[cls]
    sizes = [1,2] if cls < 2 else [2,3]
    skip = {1: {(3,)}, 2: {(1,7),(5,7)}, 3: {(0,3),(0,1),(1,2)}}[cls]
    need=set()
    for size in sizes:
        for J in combinations(range(20),size):
            if any(canon(S,I) in need for I in combinations(J,size-1)):continue
            if canon(S,J) not in skip: need.add(canon(S,J))
    return sorted(need)
def dual(c):
    return tuple((-1)**(sum(t)-3)*c[T.index(tuple(i for i in E if i not in t))] for t in T)
def allforms():
    for cls in [1,2,3]:
        for J in needed(cls):
            c=tuple(0 if i in J else s for i,s in enumerate(reps[cls]))
            for b in [c,dual(c)]:
                for i in E:
                    yield perm(b,[i]+[j for j in E if j!=i])
bits=list(product((0,1),repeat=5))
codes=[sum(t*3**j for j,t in enumerate(row)) for row in bits]
@lru_cache(None)
def data(w):
    a=sum(w)
    b=sum(x*y for x,y in combinations(w,2))
    d=sum(x*y*z for x,y,z in combinations(w,3))
    f=prod(w)
    e=sum(f//u for u in w)
    D=d*d-4*a*f
    return a,b,d,e,f,isqrt(D*10**8)+1
def tangent(c,lo,hi,x):
    A=table(c)
    counts=Counter()
    @lru_cache(None)
    def val(w):
        u=upper(A,(x,)+w)
        a,b,d,e,f,l=data(w)
        assert u>0 and l*l >= 10**8*(d*d-4*a*f) and l>0
        return a,b,d,e,f,l,2*u-10000*(d+x*b)
    def visit(L,H,depth):
        counts[depth]+=1
        z=[val(tuple(h if bit else l for bit,l,h in zip(row,L,H))) for row in bits]
        out=[0]*243
        for i,(a,b,d,e,f,l,u) in zip(codes,z):
            for j,(_,B,D,E,F,_,V) in zip(codes,z):
                out[i+j]+=10**8*(d*(D+x*B)-4*a*F-2*x*(f+a*E))-l*V
        if min(out)>=0:return True
        if depth>=24: return False
        i=max(range(5),key=lambda i:H[i]-L[i])
        m=(H[i]+L[i])//2
        assert L[i]<m<H[i]
        return visit(L,H[:i]+(m,)+H[i+1:],depth+1) and visit(L[:i]+(m,)+L[i+1:],H,depth+1)
    return visit((lo,)*5,(hi,)*5,0),sum(counts.values()),val.cache_info().misses

def bridge(c,lo,hi,x,y):
    A=table(c)
    counts=Counter()
    @lru_cache(None)
    def val(w):
        u=upper(A,w)
        return u,10000*sum(prod(t) for t in combinations(w,3)),sum(w),sum(prod(t) for t in combinations(w,5))
    def visit(L,H,depth):
        counts[depth]+=1
        z=[val(tuple(h if bit else l for bit,l,h in zip(row,L,H))) for row in product((0,1),repeat=6)]
        out=[0]*729
        B=codes+[j+243 for j in codes]
        for i,(u,e,g,f) in zip(B,z):
            for j,(v,_,b,a) in zip(B,z):
                out[i+j]+=v*(e-u)-10**8*g*a
        if min(out)>=0:return True
        if depth>=25:return False
        i=max(E,key=lambda i:(H[i]-L[i])*prod(L)//L[i])
        m=(H[i]+L[i])//2
        assert L[i]<m<H[i]
        return visit(L,H[:i]+(m,)+H[i+1:],depth+1) and visit(L[:i]+(m,)+L[i+1:],H,depth+1)
    return visit((x,)+(lo,)*5,(y,)+(hi,)*5,0),sum(counts.values()),val.cache_info().misses

def verify_tail():
    assert [len(needed(i)) for i in (1,2,3)] == [7,37,8]
    forms=sorted(set(allforms()))
    assert len(forms)==622
    for method,args in [(tangent,(960,1152,48)),(bridge,(960,1152,48,192))]:
        nodes=vertices=0
        for c in forms:
            ok,n,v=method(c,*args)
            assert ok,(method.__name__,c,n,v)
            nodes+=n
            vertices+=v
        print(method.__name__,len(forms),nodes,vertices,flush=True)
        assert (nodes,vertices)==((1672,23870) if method is tangent else (700,41056))

if __name__=='__main__':
    verify_tail()
