"""Polynomial verification in the twenty independent normal-form entries."""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions.")


class Polynomial(Counter):
    # Five bits per variable. All exponents are below 32.
    def __add__(self, other):
        result = Polynomial(self)
        result.update(other)
        return result

    def __sub__(self, other):
        result = Polynomial(self)
        result.subtract(other)
        return result

    def __mul__(self, other):
        if isinstance(other, int):
            return Polynomial({k: v*other for k, v in self.items()})
        result = Polynomial()
        for i, a in self.items():
            for j, b in other.items():
                result[i+j] += a*b
        return result

    __rmul__ = __mul__

    def square(self):
        return self*self

    def half(self):
        assert all(v % 2 == 0 for v in self.values())
        return Polynomial({k: v//2 for k, v in self.items()})


def multiply(left, right, exterior=False):
    result = {}
    for a, f in left.items():
        for b, g in right.items():
            if exterior and a & b:
                continue
            inversions = sum(i > j for i in a for j in b)
            sign = (-1)**(inversions + len(a & b))
            t = a ^ b
            result[t] = result.get(t, Polynomial()) + sign*(f*g)
    return result


def contract(form, i):
    return {t-{i}: (-1)**sum(j < i for j in t)*v
            for t, v in form.items() if i in t}


def inner(left, right):
    return sum((left[t]*right[t] for t in left.keys() & right.keys()), Polynomial())


def half_square(form):
    q = multiply(form, form)
    assert not any((q.pop(frozenset())-inner(form, form)).values())
    assert all(len(t) == 4 or not any(v.values()) for t, v in q.items())
    return {t: v.half() for t, v in q.items() if any(v.values())}


def verify_normal():
    xyz = range(3)
    tail = range(3, 7)
    indices = range(7)
    a, h, *variables = [Polynomial({1 << (5*i): 1}) for i in range(20)]
    A = {frozenset((i, j, k)): variables.pop()
         for i in xyz for j, k in combinations(tail, 2)}
    assert not variables
    B = {frozenset((3, 4, 5)): h}
    F = {**A, **B, frozenset(xyz): a}
    U, S, N = a.square(), inner(A, A), inner(F, F)
    Q, R = half_square(F), half_square(A)
    P = multiply({frozenset(xyz): Polynomial({0: 1})}, A)
    left, right = multiply(A, B), multiply(B, A)
    C = {t: (left[t]+right[t]).half() for t in left}
    c2 = inner(C, C)
    links = [contract(F, i) for i in indices]
    m2 = sum((inner(x, y).square() for x, y in product(links, repeat=2)), Polynomial())
    d6 = 3*N.square()-m2+2*inner(Q, Q)
    alpha = [contract(A, i) for i in xyz]
    w2, trace, b2 = Polynomial(), Polynomial(), Polynomial()
    b = {}
    for i in indices:
        for j in indices:
            if i < 3 and j < 3:
                w = multiply(alpha[i], alpha[j], True)[frozenset(tail)]
                w2 = w2 + w.square()
                if i == j:
                    trace = trace + w
            two = multiply(links[i], links[j], True)
            value = multiply(two, F, True).get(frozenset(indices), Polynomial())
            assert all(v%3==0 for v in value.values())
            b[i,j] = Polynomial({k:v//3 for k,v in value.items()})
            if i>=3:continue
            b2 = b2 + (1 if j < 3 else 2)*value.square()
    rhs = (6*U*(S+h.square())+4*a*inner(P, R)+6*inner(R, R)
           +3*(w2-trace.square())+6*c2)
    assert not any((d6-rhs).values())
    assert not any((b2-9*U*(w2+2*c2)).values())
    def eq(x,y=Polynomial()):
        assert not any((x-y).values()), [(k,v) for k,v in (x-y).items() if v][:3]
    V=frozenset(tail)
    r=R.pop(V)
    eq(2*r+trace)
    n=sum((b[i,i] for i in tail),Polynomial())
    eq(2*inner(P,multiply({V:Polynomial({0:1})},R))+3*n)
    for i in xyz:
        for j in xyz:
            eq(b[i,j],a*multiply(alpha[i],alpha[j],True)[V])
    CC=multiply(C,C)
    eq(CC.pop(frozenset()),c2)
    eq(CC.get(V,Polynomial()))
    H={}
    for i in xyz:
        for j in tail:
            assert all(k%32==1 for k,v in b[i,j].items() if v)
            H[i,j]=Polynomial({k-1:v for k,v in b[i,j].items() if v})
    eq(sum((x.square() for x in H.values()),Polynomial()),c2)
    minors=sum(((H[i,k]*H[j,l]-H[i,l]*H[j,k]).square() for i,j in combinations(xyz,2) for k,l in combinations(tail,2)),Polynomial())
    eq(inner(CC,CC),4*minors)
    print("Normal form identities verified.")


if __name__ == "__main__":
    verify_normal()
