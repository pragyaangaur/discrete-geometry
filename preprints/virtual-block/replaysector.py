"""Use direct gap formulas to reconstruct all the sector substitutions."""
from itertools import permutations
from math import comb
import sectors as s
import axis
import replay as previous

w = axis.w
word = s.word
c = previous.c
convert = previous.convert


def large(i,j):
    F,L,P,N,T = previous.check(word,i)
    x = c.w
    p = x[i] ** 2 + x[j] ** 2
    a = {
        k: x[i] * L[i].get(k, 0) + x[j] * L[j].get(k, 0)
        for k in L[i].keys() | L[j].keys()
    }
    H = c.mul(c.mul(a, a, True), F, True)
    # Contract with the perpendicular axis and retain only outside blades.
    d = {
        k: x[j] * L[i].get(k, 0) - x[i] * L[j].get(k, 0)
        for k in L[i].keys() | L[j].keys()
        if not {i, j}.intersection(k)
    }
    f = {k: v for k, v in F.items() if i not in k and j not in k}
    loss = p * c.inner(f, f) + c.inner(d, d)
    q = (P + c.E * (18 * T - 30 * N)) * p**3 + c.inner(H, H) * (
        40 * c.E * p - 280 * loss
    )
    w = axis.w
    y = axis.raw(word, i, j, True)[1]
    assert convert(q) == y * (w[i] + w[j]) ** 3
    return convert(P)


def check(p,order,second,k):
    i,j,h,l = order
    x,y,z,t = (w[r] for r in order)
    v = list(w)
    if second:
        d = t+(y if k==0 else 0)
        gap = z+(y if k==1 else 0)
        extra = x+(y if k==2 else 0)
        a = 2*d+gap+extra
        b = (2*y,2*t+y,2*t+z+y)[k]
        indices = (i,j) if k==2 else (i,)
    else:
        extra = x+(y if k==0 else 0)
        d = extra+t+(y if k==1 else 0)
        gap = z+(y if k==2 else 0)
        a = d+gap+extra
        b = (2*y,2*x+y,2*x+t+y)[k]
        indices = ()
    v[i],v[j],v[h],v[l] = a,b,d+gap,d
    direct = p.compose(*v)
    rows = {}
    for ex,value in direct.terms():
        degree = int(sum(ex[r] for r in indices))
        rows.setdefault(degree,{})[ex] = value
    u = sum(w[r] for r in axis.I if r not in order)
    base = sum((w[r] for r in indices),0*w[0])
    n = max(rows)
    checkpoly = sum(axis.ctx.from_dict(row)*u**m*
                    sum(comb(n-m,b)*base**b for b in range(n-m+1))
                    for m,row in rows.items())
    mapping,axes = s.central(order,second,k)
    assert tuple(mapping)==tuple(v) and axes==indices
    assert checkpoly==s.simplex(p.compose(*mapping),axes)


for first,last in permutations(s.pairs):
    for i,j in permutations(first):
        p = large(i,j)
        for h,l in permutations(last):
            for mode in (0,1):
                for k in range(3):
                    check(p,(i,j,h,l),mode,k)
            print("Checked",i,j,h,l,flush=True)
