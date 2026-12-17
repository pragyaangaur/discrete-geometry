"""Exact sawtooth discrepancy and checks of the sufficient condition."""
from math import gcd
from fractions import Fraction as F

def discrepancy(N,A):
    m=2*N
    assert gcd(m,A)==1
    x=lo=hi=0
    for j in range(m):
        x+=2*(A*j%m)+1-m
        lo=min(lo,x);hi=max(hi,x)
    assert x==0
    return F(hi-lo,m)

def quotients(m,a):
    while a:
        yield m//a
        m,a=a,m%a

if __name__=='__main__':
    for N in range(2,102,2):
        for A in range(1,2*N,2):
            if gcd(2*N,A)>1:continue
            D=discrepancy(N,A)
            assert D<=F(N,2)
            assert D<=3*sum(quotients(2*N,A))
            assert D==discrepancy(N,-A)
    for N,A in [(2,1),(100,1),(100,123),(1156,1429),(23184,28657),(100000,123607)]:
        D=discrepancy(N,A)
        print(N,A,D,13*D+16,float(13*D+16))
