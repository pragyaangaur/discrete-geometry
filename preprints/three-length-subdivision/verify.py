"""Exact symbolic calculations for three subdivided short steps. Requires SymPy."""
from itertools import permutations
import sympy as s

a,b,c,x,y,z=s.symbols('a b c x y z')
L=a+b+c
C=s.Matrix([[1,-1,-1],[1,1,-1],[1,-1,1]])
U=s.Matrix([[0,a-b+c,a+b-c],[a-b+c,0,-a+b+c],[a+b-c,-a+b+c,0]])/2
V=s.Matrix([[-a-b,a+b+2*c,L],[-L,-L,L],[-2*a-b-c,b+c,-L]])
Z=s.Matrix([[-2,0,-2],[2,-2,0],[2,0,-2]])
zero=(0,0,0,0)
def add(u,v):return tuple(i+j for i,j in zip(u,v))
def neg(u):return tuple(-i for i in u)
def sub(u,v):return add(u,neg(v))
def mul(u,v):return tuple(sum(u[j]*v[k-j] for j in range(k+1)) for k in range(4))
def det(rows):
    out=zero
    for p in permutations(range(4)):
        if any(rows[i][j]==zero for i,j in enumerate(p)):continue
        v=(1,0,0,0)
        for i,j in enumerate(p):v=mul(v,rows[i][j])
        out=add(out,neg(v) if sum(i>j for k,i in enumerate(p) for j in p[k+1:])%2 else v)
    return tuple(s.expand(i) for i in out)
def diff(P,Q):return list(map(sub,P,Q))
def plus(P,Q):return list(map(add,P,Q))

S=[];B=[]
for i,(r,w) in enumerate(zip((a,b,c),(x,y,z))):
    u=U.row(i).dot(U.row(i))
    v=V.row(i).dot(V.row(i))
    assert s.expand(C.row(i).dot(V.row(i))+3*L)==0
    assert C.row(i).dot(Z.row(i))==0 and Z.row(i).dot(Z.row(i))==8
    S.append([(0,r*C[i,j],r*V[i,j],(r*(3*L**2-v)/6+w)*C[i,j]) for j in range(3)]+[zero])
    B.append([(int(i==j),U[i,j],-u*int(i==j)/2,-u*U[i,j]/2) for j in range(3)]+[zero])
points=[[zero]*4]
for step in [S[0],B[0],S[1],B[1],[zero]*3+[(1,0,0,0)],S[2],B[2]]:
    points.append(plus(points[-1],step))
codes='1236 1267 1345 1356 2347 2367 3456 3467 4567 0145 0167'.split()
bulges={'0145':(0,6),'0167':(0,2),'1236':(1,2),'2347':(1,2),'2367':(1,4),'3456':(2,4),'1356':(2,2),'4567':(2,2)}
# Values for the two faces of each edge are computed below.
total=zero
for code in codes:
    I=list(map(int,code))
    def side(P):
        return det([diff(points[j],points[I[0]]) for j in I[1:]]+[diff(P,points[I[0]])])
    sign=1 if code=='2347' else -1
    result=[]
    for j in range(8):
        if j in I:continue
        d=side(points[j])
        l=next(k for k,x0 in enumerate(d) if x0!=0)
        assert all(k>0 for k in s.Poly(sign*d[l],a,b,c,x,y,z).coeffs())
        result.append((l,s.factor(d[l])))
        if j==0:total=add(total,d if sign==1 else neg(d))
    print(code,result)
    if code in bulges:
        i,h=bulges[code]
        P=plus(points[[0,2,5][i]],[(u,0,0,0) for u in Z.row(i)]+[zero])
        val=-sign*side(P)[1]
        print('outward',val)
        assert s.expand(val-h*[a,b,c][i])==0
G=b*(5*a*c-a*a-a*b-b*c-c*c)
target=(1,3*L,-3*L**2/2,-8*L**3/3-4*(a**3+b**3+c**3)/3+G+3*(x+y+z))
assert all(s.expand(i-j)==0 for i,j in zip(total,target))
print('All determinant coefficients checked')
