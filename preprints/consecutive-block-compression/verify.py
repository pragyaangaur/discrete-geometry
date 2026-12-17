"""Exact coefficient tests in Z[x,y,z,b]. Run with assertions enabled."""
if not __debug__:
    raise RuntimeError("Enable assertions")
class P(dict):
    def __add__(self,other):
        if isinstance(other,int):other=P({(0,0,0,0):other})
        out=P(self)
        for k,c in other.items():out[k]=out.get(k,0)+c
        return out
    __radd__=__add__
    def __neg__(self):return P({k:-c for k,c in self.items()})
    def __sub__(self,other):return self+(-other)
    def __rsub__(self,other):return other+(-self)
    def __mul__(self,other):
        if isinstance(other,int):return P({k:other*c for k,c in self.items()})
        out=P()
        for k,c in self.items():
            for j,d in other.items():
                h=tuple(a+b for a,b in zip(k,j))
                out[h]=out.get(h,0)+c*d
        return out
    __rmul__=__mul__
    def __pow__(self,n):
        assert n==2
        return self*self
x,y,z,b=[P({tuple(int(i==j) for j in range(4)):1}) for i in range(4)]
def check(p,limit):
    assert all(c>=0 for c in p.values())
    assert all(k[3]<=limit for k,c in p.items() if c)
    counts=[sum(c>0 and k[3]==i for k,c in p.items()) for i in range(limit+1)]

    return counts

def verify(case,n,X,t):
    U=2*X*n; W=2*t*n; A=n*n+X*X; E=n*n+t*t
    V=U*(t*t-n*n)+W*(n*n-X*X)
    Q=U*W-(n*n-X*X)*(t*t-n*n)
    H=t*t*(1+z)+n*n*(z-1) if case!=3 else (n*n+t*t)*z
    Z=1+z
    G=H-Z*(t*t-n*n)
    a=(1+b)*A
    F=A if case==1 else A+b*(n*n-X*X)
    j=H*A*A-Z*U*V
    jd=Z*U*V
    d=W*(a*A*H+Z*Q*F)
    dd=H*V*F
    B=W*a*(U*a*H+W*Z*A*F)*H+W*Z*d*F-W*Z*dd*F
    l=j*W*a*V+jd*A*E**2*F
    ld=jd*W*a*V
    e=d if case==3 else 2*d-W*a*A*G
    f=l*B*W*U*A+e*V*ld*H*A*F-(U*a*H+W*Z*A*F)*ld*dd*W*U
    print(case,check(d,2),check(B,3),check(e*l-dd*ld,2),check(f,3))

verify(1,1,1+x,1+x+y)
verify(2,1+x,x,1+x+y)
verify(3,1+x+y,x,x+y)
