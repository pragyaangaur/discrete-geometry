"""Rational arithmetic checks of frequency sums, moments and leading factors."""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Enable assertions')
for d in range(3,501):
    a=range(1-d,d,2)
    u=F(sum(k*k for k in a),d)
    v=F(sum(k**4 for k in a),d)-u*u
    assert u==F(d*d-1,3)
    assert v==F(4*(d*d-1)*(d*d-4),45)
    m=d-2
    S=F(m*(m+4),5)
    Q=2*S-m
    assert 3*Q-S==m*(m+1)
    assert u*4*S/v==3
print('Exact coefficient checks passed for d = 3 through 500.')
