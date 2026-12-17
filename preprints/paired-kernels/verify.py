"""Exact polynomial and endpoint comparisons. Requires SymPy."""
import sympy as s
z=s.Symbol('z')
r=s.Rational
U=1+r(707,1000)*z+r(288,1000)*z**2
V=z+r(3,2)*z**2+r(4,5)*z**3
F=U/(1-V)
L=s.expand(10**6*U*(1-V))
N=s.expand(10**6*z*(s.diff(U,z)*(1-V)+U*s.diff(V,z)))
K=L+N
J=s.diff(N,z)*L-N*s.diff(L,z)
A=s.expand(2000*(N/z)*K**4-J*(1000*(K+L)*K**2+408*L*N**2))
assert s.Poly(A,z).degree()==23 and A.subs(z,0)==0
assert min(s.Poly(A/z,z).all_coeffs())>0
m=N/L
a=1+1/m
derivative=2*s.log(F)-s.log(1+m)-1/a-r(136,1000)/a**3
assert s.cancel(s.diff(derivative,z)-A/(1000*L*K**4))==0
l,h=r(2607,10000),r(2608,10000)
assert m.subs(z,l)<1<m.subs(z,h)
assert F.subs(z,l)/h>r(74,10)
assert r(74,10)**2*r(314,100)*r(1017,1000)>64*r(2719,1000)
print(L,N,min(s.Poly(A/z,z).all_coeffs()))
