"""Rigorous enclosure of normal integrals on the two endpoint triangles."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError('Use Python with assertions enabled.')
P=F(314159265358979323846,10**20)
def atan(q,n):
    return sum(F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n))
assert P < 16*atan(5,18)-4*atan(239,5)
assert 16*atan(5,19)-4*atan(239,6)<P+F(1,10**20)
S=10**13

assert F(7)**61/factorial(61)<F(1,10**25)
@lru_cache(None)
def at(x):
    # all numbers are integral in units 1/S
    t=2*P*x
    z=t*t
    def series(k):
        r=F(1)
        for j in range(k,1,-2):
            r=1-r*z/(j*(j-1))
        return r
    c=series(60)
    s=series(61)*t
    A=2*(1-c)-t*s
    B=t+t*c-2*s
    C=t-s
    W=4*P*(B+C)
    w=4*P*(2*(1-c)-t*s)
    u=s-t*c
    v=1-c-t*s
    r=isqrt(int(S*S*((u*u+v*v)/2+(1-c)**2)))
    return tuple(int(i*S) for i in (A,B,C,W,w))+(r,)
E=10
def mass(a,b):
    M=at(a);N=at(b)
    x,y,z=[N[i]-M[i] for i in range(3)]
    return N[3]-M[3]-2*E,isqrt((x*x+y*y)//2+z*z)+4*E
def length(x):
    y=int(x*2*P*S)+1
    assert y>=x*2*(P+F(1,10**20))*S
    return y
def tail(a,b):
    return length(b-a)*(at(b)[5]+E)//S+1
def check(a,b,c,d,out):
    # omitted set is [u,v] or its complement, a<=u<=b, c<=v<=d
    if a>d:return 'empty'
    if out:
        if b<=F(1,8) and c>=F(7,8):return 'ends'
        l,_=mass(0,a);r,_=mass(d,1)
        w=l+r
        m=at(a);n=at(d);t=at(1)
        i,j,k=[m[e]+t[e]-n[e] for e in range(3)]
        R=isqrt((i*i+j*j)//2+k*k)+6*E
    else:
        if d<=F(1,8) or a>=F(7,8):return 'ends'
        if length(d-a)*(at(d)[5]+E)**2 < (min(at(a)[4],at(d)[4])-E)*S**2:
            return 'short'
        if b>c:return ''
        w,R=mass(b,c)
    R+=tail(a,b)+tail(c,d)
    if R*R<w*S:return 'gap'
    return ''
def verify(out):
    stats=Counter()
    def box(a,b,c,d,level):
        test=check(a,b,c,d,out)
        if test:
            stats[test]+=1
            stats['depth']=max(stats['depth'],level)
            return
        assert level<25,(a,b,c,d,out)
        m=(a+b)/2;n=(c+d)/2
        for x,y in [(a,m),(m,b)]:
            for z,w in [(c,n),(n,d)]:
                box(x,y,z,w,level+1)
    box(F(0),F(1),F(0),F(1),0)
    print('omitted complement' if out else 'omitted interval',stats)
if __name__=='__main__':
    verify(False)
    verify(True)
