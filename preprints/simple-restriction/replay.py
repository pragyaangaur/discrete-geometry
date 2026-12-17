"""Recompute each new disk polynomial in square-root variables."""
import disks
import crosscheck as c
from math import prod


def replay(word):
    entries = dict(zip(disks.triples,[int(x)-1 for x in word]))
    form = {k:v*prod(c.w[i] for i in k) for k,v in entries.items() if v}
    links = [{tuple(j for j in t if j!=i):(-1)**t.index(i)*v
              for t,v in form.items() if i in t} for i in disks.I]
    trace = {}
    norm = 0
    for i,g in enumerate(links):
        for j,h in enumerate(links):
            b = c.mul(c.mul(g,h,True),form,True)
            norm += c.inner(b,b)
            if i==j:
                for k,v in b.items():
                    trace[k] = trace.get(k,0)+v
    z = c.polynomial(entries,2)+c.E*(10*norm+18*c.inner(trace,trace))
    terms = {}
    for k,v in z.terms():
        assert all(a%2==0 for a in k) and int(v)==v
        terms[tuple(int(a)//2 for a in k)] = int(v)
    assert disks.ctx.from_dict(terms)==disks.polynomial(word)
    print("Confirmed",word)


for word in disks.check_words():
    replay(word)
