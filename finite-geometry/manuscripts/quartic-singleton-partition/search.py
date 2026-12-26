"""Search for a line partition of the complement of the binary cube in AG(3,4)."""
import itertools
from z3 import Bool, Or, PbEq, Solver, sat

q=4
def mul(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1
        a<<=1
        if a&4:a^=7
    return c

def dot(a,b):
    return mul(a[0],b[0])^mul(a[1],b[1])^mul(a[2],b[2])
P=list(itertools.product(range(4),repeat=3))
idx={p:i for i,p in enumerate(P)}
S={idx[p] for p in itertools.product([0,1],repeat=3)}
lines=sorted({tuple(sorted(idx[tuple(a[j]^mul(t,v[j]) for j in range(3))] for t in range(4)))
              for a in P for v in P[1:]})
LL=[l for l in lines if not S.intersection(l)]
planes=sorted({tuple(idx[x] for x in P if dot(a,x)==c) for a in P[1:] for c in range(4)})
sel=[Bool(f'l{i}') for i in range(len(LL))]
s=Solver();s.set(timeout=30000)
for x in set(range(len(P)))-S:
    s.add(PbEq([(sel[i],1) for i,l in enumerate(LL) if x in l],1))
for H in planes:
    H=set(H)
    s.add(Or(*(sel[i] for i,l in enumerate(LL) if len(H.intersection(l))==1)))
print('candidates',len(LL),flush=True)
r=s.check();print(r,flush=True)
if r==sat:
    m=s.model()
    selected=[l for i,l in enumerate(LL) if bool(m.eval(sel[i]))]
    print('lines',selected,flush=True)
    print('singletons',sorted(S),flush=True)
    print('coordinate lines',[[P[x] for x in l] for l in selected],flush=True)
