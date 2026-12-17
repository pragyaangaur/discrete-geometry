"""Exact check for the three exceptional squarefree kernels with three primes."""
from fractions import Fraction as F
from math import factorial
from eventual import cyclotomic

def patterns(r):
    # Prefix division by the monic cyclotomic polynomial (constant term one).
    f = cyclotomic(r)
    m = (r+1)//2
    assert f[0] == 1
    def rec(a,i):
        if i > m-len(f):
            if max(map(abs,a)) == 1:
                yield a
            return
        for v in [-1,0,1]:
            b = a[:]
            for j,c in enumerate(f):
                b[i+j] += (v-a[i])*c
            yield from rec(b,i+1)
    yield from rec([0]*m,0)

def interval(r,d):
    # 333/106 < pi < 355/113. Lipschitz error and degree 15 Taylor remainder.
    x = F(2*d*333,106*r)
    y = sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(8))
    e = F(355,113)-F(333,106) + x**16/factorial(16)
    return y-e,y+e

def margin(h,w):
    P = [i for i,x in enumerate(h) if x==1]
    R = [i for i,x in enumerate(h) if x==-1]
    assert P and R
    good = 2*sum(w[abs(i-j)][0] for i in P for j in R)
    bad = 0
    for j,v in enumerate(h):
        if v: continue
        lo = sum(w[abs(i-j)][0] for i in P)-sum(w[abs(i-j)][1] for i in R)
        hi = sum(w[abs(i-j)][1] for i in P)-sum(w[abs(i-j)][0] for i in R)
        bad += max(abs(lo),abs(hi))
    return good-bad

if __name__ == '__main__':
    for r,count in [(105,32),(165,6),(195,2)]:
        w = [interval(r,d) for d in range((r+1)//2)]
        gaps = [margin(h,w) for h in patterns(r)]
        assert len(gaps)==count and min(gaps)>70
        print(r,count,'minimum lower bound rounded down',min(gaps)//1)
