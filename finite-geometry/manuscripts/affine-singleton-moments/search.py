"""Find line-and-singleton partitions of AG(3,3), with six singletons and no proper unions."""
import itertools
from z3 import Bool, Or, PbEq, AtMost, Solver, sat

q=3
points=list(itertools.product(range(q),repeat=3))
idx={x:i for i,x in enumerate(points)}
lines=sorted({tuple(sorted(idx[tuple((a[j]+t*v[j])%q for j in range(3))] for t in range(q)))
              for a in points for v in points[1:]})
planes=sorted({tuple(idx[x] for x in points if sum(u*v for u,v in zip(a,x))%q==c)
               for a in points[1:] for c in range(q)})
assert len(lines)==117 and len(planes)==39
sel=[Bool(f'l{i}') for i in range(len(lines))]
s=Solver()
s.add(PbEq([(x,1) for x in sel],7))
for x in range(len(points)):
    s.add(AtMost(*(sel[i] for i,l in enumerate(lines) if x in l),1))
for l in lines:
    s.add(Or(*(sel[i] for i,m in enumerate(lines) if set(l)&set(m))))
for P in planes:
    s.add(Or(*(sel[i] for i,l in enumerate(lines) if len(set(P)&set(l))==1)))
assert s.check()==sat
selected=[l for i,l in enumerate(lines) if bool(s.model().eval(sel[i]))]
S=sorted(set(range(len(points)))-set(itertools.chain.from_iterable(selected)))
assert len(S)==6
print('lines',selected)
print('singletons',S)
print('coordinate lines',[[points[x] for x in l] for l in selected])
print('coordinate singleton set',[points[x] for x in S])
