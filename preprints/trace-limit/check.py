"""Two exact exterior and Clifford algebra computations for the trace bound."""
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "eight-step-disks"))
from frame import Polynomial, contract, half_square, inner, multiply

if not __debug__:
    raise RuntimeError("Enable assertions")


def variables(n):
    return [Polynomial({1 << (5*i): 1}) for i in range(n)]


def form(terms):
    return {frozenset(int(j) for j in k): v for k,v in terms.items()}


def sq(f):
    return inner(f,f)


def wedge(f,g):
    return multiply(f,g,True)


def check_pair():
    x,y,a,b,c,d,e,f,g,h,i,j = variables(12)
    A = form({"12":x,"34":y})
    B = form(dict(zip("12 34 13 24 14 23 15 25 35 45".split(),
                      (a,b,c,d,e,f,g,h,i,j))))
    C = {k:v for k,v in multiply(A,B).items() if len(k)==2}
    lhs = sq(C)+2*sq(wedge(A,B))-2*inner(wedge(A,A),wedge(B,B))
    rhs = (2*(x*b-y*a).square()+(x*c+y*d).square()+(y*c+x*d).square()
           +(x*e-y*f).square()+(y*e-x*f).square()
           +(x.square()+2*y.square())*(g.square()+h.square())
           +(y.square()+2*x.square())*(i.square()+j.square()))
    assert not any((lhs-rhs).values())
    print("Two-form identity confirmed")


def example():
    t,u = variables(2)
    F = form({"123":Polynomial({0:1}),"157":t,"168":-1*t,"456":u,"478":u})
    Q = half_square(F)
    L = [contract(F,j) for j in range(1,9)]
    N = sq(F)
    D6 = 3*N.square()-sum((inner(a,b).square() for a,b in product(L,repeat=2)),Polynomial())+2*sq(Q)
    cube = inner(multiply(Q,Q),Q)
    norm9 = Polynomial()
    trace = {}
    for a,b in product(L,repeat=2):
        entry = wedge(wedge(a,b),F)
        norm9 = norm9 + sq(entry)
        if a is b:
            for k,v in entry.items():
                trace[k] = trace.get(k,Polynomial())+v
    d6 = D6-6*(N-Polynomial({0:1}))-2*cube
    x,y = t.square(),u.square()
    assert not any((d6-6*(y.square()+4*x*y-x.square()-8*x*y*(x+y))).values())
    assert not any((norm9-36*(x+y).square()).values())
    assert not any((sq(trace)-4*(3*x+y).square()).values())
    print("All three example identities confirmed")


def jacobi():
    values = variables(32)
    al = [{frozenset(k):values.pop() for k in combinations(range(4,9),2)}
          for _ in range(3)]
    B = form({"456":values.pop(),"478":values.pop()})
    def deriv(x,y):
        xy,yx = multiply(x,y),multiply(y,x)
        out = {}
        for t in xy.keys() | yx.keys():
            p = xy.get(t,Polynomial())-yx.get(t,Polynomial())
            if any(p.values()):
                out[t] = p.half()
        return out
    beta = [deriv(x,B) for x in al]
    A = {t|{i}:v for i,x in enumerate(al,1) for t,v in x.items()}
    H = {t|{i}:v for i,x in enumerate(beta,1) for t,v in x.items()}
    P = multiply(form({"123":Polynomial({0:1})}),A)
    lhs = inner(P,multiply(H,H))
    rhs = sum((inner(deriv(deriv(al[i],al[j]),B),beta[k])
               for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]),Polynomial())
    assert not any((lhs+rhs).values())
    print("Cyclic identity confirmed")


if __name__ == "__main__":
    check_pair()
    example()
    jacobi()
