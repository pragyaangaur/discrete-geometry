"""Independent bit-vector encoding of the unrestricted normalized binary q-graph."""
from z3 import BitVec, Bool, And, Not, ULT, Extract, Xor, Solver, sat
from functools import lru_cache, reduce
from itertools import combinations
import sys,json

# Identity action: no symmetry restriction.
def g(x):return x
assert all(g(g(g(x)))==x for x in range(128))
orbit={}
for x in range(1,128):
    r=min(x,g(x),g(g(x)))
    t=0;y=r
    while y!=x:y=g(y);t+=1
    orbit[x]=(r,t)
reps=sorted(set(r for r,_ in orbit.values()))
fixed=[r for r in reps if g(r)==r]
a={r:BitVec(f'a{r}',7) for r in reps}
b={r:BitVec(f'b{r}',7) for r in reps}
s=Solver();s.set(timeout=int(sys.argv[1])*1000)
@lru_cache(None)
def parity(v,mask):
    bits=[Extract(i,i,v)==1 for i in range(7) if mask>>i&1]
    return reduce(Xor,bits,False)
@lru_cache(None)
def adj(r,y):
    return And(Not(parity(a[r],y)),Not(parity(b[r],y)))
def adj_any(x,y):
    r,t=orbit[x]
    for _ in range((3-t)%3):y=g(y)
    return adj(r,y)
for r in reps:
    s.add(ULT(0,a[r]),ULT(a[r],b[r]),ULT(b[r],a[r]^b[r]),adj(r,r))
s.add(a[1]==32,b[1]==64)
for r in fixed:
    for y in range(1,128):s.add(adj(r,y)==adj(r,g(y)))
pairs=set()
for x,y in combinations(range(1,128),2):
    pair=min(tuple(sorted(v)) for v in [(x,y),(g(x),g(y)),(g(g(x)),g(g(y)))])
    pairs.add(pair)
for x,y in sorted(pairs):
    s.add(adj_any(x,y)==adj_any(y,x))
print('representatives',len(reps),'pair constraints',len(pairs),flush=True)
r=s.check();print(r,flush=True)
if r==sat:
    m=s.model()
    AA={r:m.eval(a[r]).as_long() for r in reps}
    BB={r:m.eval(b[r]).as_long() for r in reps}
    def dot(x,y):return (x&y).bit_count()%2
    N={}
    for x in range(1,128):
        r,t=orbit[x]
        members=[]
        for y in range(128):
            z=y
            for _ in range((3-t)%3):z=g(z)
            if dot(AA[r],z)==dot(BB[r],z)==0:members.append(y)
        N[x]=members
    assert all(len(N[x])==32 and x in N[x] for x in N)
    assert all((x in N[y])==(y in N[x]) for x in N for y in N)
    print('found graph',flush=True)
    with open('qgraph-independent-witness.json','w') as f:
        json.dump({'neighborhoods':N,'a':AA,'b':BB},f)
