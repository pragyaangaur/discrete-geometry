"""Exact adapted-frame identity and rational Gram certificate. Standard library."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "eight-step-disks"))
from frame import Polynomial, half_square, multiply, inner, contract

if not __debug__:
    raise RuntimeError("Enable assertions")

one = Polynomial({0: 1})
variables = {x: Polynomial({1 << (5*i): 1}) for i,x in enumerate("abpqrstuvwxyk")}
a,b,p,q,r,s,t,u,v,w,x,y,k = variables.values()


def defect(F):
    U = F[frozenset((1,2,3))].square()
    Q = half_square(F)
    links = [contract(F,i) for i in range(1,9)]
    N = inner(F,F)
    D6 = 3*N.square() + 2*inner(Q,Q) - sum(
        (inner(h,l).square() for h,l in product(links,repeat=2)), Polynomial())
    cube = inner(multiply(Q,Q),Q)
    norm9 = Polynomial()
    trace = {}
    for i,j in product(range(8),repeat=2):
        H = multiply(multiply(links[i],links[j],True),F,True)
        norm9 = norm9 + inner(H,H)
        if i==j:
            for blade,value in H.items():
                trace[blade] = trace.get(blade,Polynomial())+value
    d6 = U*(D6-6*U*(N-U))-2*cube
    return 2*norm9-3*inner(trace,trace)-6*d6


def positive(matrix):
    # Successive exact Schur complements.
    while matrix:
        h = matrix[0][0]
        assert h > 0
        matrix = [[val-row[0]*edge/h for val,edge in zip(row[1:],matrix[0][1:])]
                  for row in matrix[1:]]


def monomial(word):
    assert set(word) <= set("abpqrstuvwxy")
    z = one
    for c in word:
        z = z*variables[c]
    return z


def gram():
    denominator,blocks = json.loads((here / "gram.json").read_text())
    assert denominator==400 and len(blocks)==77
    radius = sum((z.square() for c,z in variables.items() if c!="k"),Polynomial())
    result = Polynomial()
    for mode,basis,values in blocks:
        n = len(basis)
        assert mode in (0,1) and 1<=n<=9 and len(values)==n*(n+1)//2
        assert all(type(v) is int for v in values)
        H = [[Fraction(values[j*(j+1)//2+i] if i<=j else values[i*(i+1)//2+j])
              for j in range(n)] for i in range(n)]
        positive(H)
        vector = list(map(monomial,basis))
        row = sum((int(H[i][j])*vector[i]*vector[j] for i,j in product(range(n),repeat=2)),
                  Polynomial())
        result = result + (row*(2*one-3*radius) if mode else 2*row)
    return result


def verify():
    # Multiply the whole form by k to remove the inverse powers.
    F = {"123":k,"145":-1*k*a,"246":k*b,"345":k*v,"346":k*w,"347":k*x,"348":k*y}
    for i,(z,l) in enumerate(zip([p,q,r,s,t,u],["56","57","58","67","68","78"])):
        F["3"+l] = k*z
        F["4"+l] = -1*z if i else -1*z-k.square()*a*b
    direct = defect({frozenset(map(int,h)):z for h,z in F.items()})
    L = r*s-q*t
    P = p*u+L
    R = r*x-q*y
    T = t*x-s*y
    low = ((2*one+3*a.square()+3*b.square())*P.square()+2*a*b*P*u
           +3*(a*b*u).square()+3*(b*(u*v-R)).square()+3*(a*(u*w-T)).square())
    high = (a*b).square()*(6*L.square()+6*(a*b+p)*L*u+2*u.square()
                            +6*R.square()+6*T.square()-6*u*(v*R+w*T))
    k2 = k.square()
    outside = 2*k2*P.square()+k2*k2*low+2*k2*k2*k2*a*b*P*u+k2*k2*k2*k2*high
    assert not any((800*direct-12*(800*outside+k2*k2*k2*gram())).values())
    print("Adapted identity and 77 positive definite Gram matrices confirmed")


if __name__ == "__main__":
    verify()
