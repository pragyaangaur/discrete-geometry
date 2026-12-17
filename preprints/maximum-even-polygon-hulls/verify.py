"""Finite comparisons in the even-polygon theorem. Python 3, rational arithmetic."""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

S = 10**10

def atan_inv(q):
    return sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(20))

# Machin identity and the alternating series error.
pi = 16*atan_inv(5)-4*atan_inv(239)
assert F(20,5**41) < F(1,10**24)
assert pi**33/factorial(33) < F(1,10**18)

def sin_lower(j,k):
    x = pi*j/k
    y = sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(16))
    return int(S*y//1)-1  # upper endpoint is this integer plus 3

r = 17320508075
assert r*r < 3*S*S < (r+1)**2
counts = [0,0,0,0]
for k in range(8,128,2):
    m = k//2
    l = [sin_lower(j,k) for j in range(k)]
    lo = l+[-x-3 for x in l]
    def sn(j): return lo[j%(2*k)]
    C = sn(m-1)
    U = S if m%2 else C
    # Scores scaled by 2*S*cos(pi/k).
    def det(i): return sn(2*i-1)+sn(2*i+1)
    def proj(i): return 2*sn(2*i+1)
    def edge(a,i,b,j):
        return max(b*(proj(j-t)+6)-a*proj(i-t) for t in range(k))
    for s in range(3,30):
        counts[0] += 1
        a = [i*m//(s+1) for i in range(1,s+1)]
        Q = 2*s*U+sum(proj(i) for i in a)
        Q += sum(det(i-j) for t,i in enumerate(a) for j in a[:t])
        # Two lines, with an arbitrary repetition count.
        if Q <= 2*s*(U+3+S)+2*(s*s//4)*(C+3):
            counts[1] += 1
            for i in range(m):
                for j in range(i,m):
                    for w in range(1,s):
                        assert Q > (2*s*(U+3)+w*(proj(i)+6)+(s-w)*(proj(j)+6)
                                    +w*(s-w)*(det(j-i)+6)),(k,s,i,j,w)
        bound = (F((C+3)*s*s*S,r)+2*s*(r+1) if s>=4 else
                 F(18*(C+3)*S,r)+F(3*(r+1)*S,C))
        if Q > bound: continue
        counts[2] += 1
        for a in range(1,s//3+1):
            for b in range(a,(s-a)//2+1):
                c = s-a-b
                for i in range(k):
                    for j in range(k):
                        T = a*b*det(i)+b*c*det(j-i)+c*a*det(-j)
                        score = (abs(T)+6*(a*b+b*c+c*a)
                                 +edge(a,0,b,i)+edge(b,i,c,j)+edge(c,j,a,0))
                        if Q <= score:
                            u,v = sorted((i,j))
                            assert (k,s)==(8,3) and sorted((u,v-u,k-v))==[2,3,3], (k,s,a,b,i,j)
                            counts[3] += 1
print(counts)
