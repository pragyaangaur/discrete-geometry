"""Check the rational margins without floating point arithmetic."""
from fractions import Fraction as F
def check():
    a,b,d=F(35,72),F(125,648),F(26,81)
    U=1-a/3-b/5
    assert 1-a-b==d
    assert (U-d/9)**2*F(1733,1000)<1+F(3,256)
    assert F(763,1000)**2*F(1733,1000)<1+F(1,108)
    assert F(173,100)*F(7,22)*(1-F(47,48)/(1+F(3,400)))>F(3,200)
    B=F(11,200)
    q=F(5,2)*d
    x=F(1,10)-B/(2*q)
    margin=F(763,1000)+B*x+q*(F(1,10)-x)**2-(U-d/10)
    assert 0<x<F(1,10) and margin>0
    print('minimum at',x,'positive gap',margin)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check()
