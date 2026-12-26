"""Search for 15-singleton line partitions using three occupied quintic planes."""
from itertools import combinations, product
from collections import defaultdict
import random, sys, json
from z3 import Bool, Or, PbEq, Solver, sat
q=5
P=list(product(range(q),repeat=3)); idx={x:i for i,x in enumerate(P)}
Q=list(product(range(q),repeat=2))
mon1=[(1,0),(0,1)]
mon2=[(2,0),(1,1),(0,2)]
mon3=[(3,0),(2,1),(1,2),(0,3)]
vals={d:[pow(x,d[0],q)*pow(y,d[1],q)%q for x,y in Q] for d in mon1+mon2+mon3}
planar_lines={frozenset(Q.index(((a[0]+t*v[0])%q,(a[1]+t*v[1])%q)) for t in range(q)) for a in Q for v in Q[1:]}
G=defaultdict(lambda:defaultdict(list))
for T in combinations(range(25),5):
    if frozenset(T) in planar_lines:continue
    if any(sum(vals[d][x] for x in T)%q for d in mon1):continue
    s2=tuple(sum(vals[d][x] for x in T)%q for d in mon2)
    s3=tuple(sum(vals[d][x] for x in T)%q for d in mon3)
    G[s2][s3].append(T)
print('eligible layers',sum(len(v) for g in G.values() for v in g.values()),'degree-two signatures',len(G),flush=True)
keys=[]
for a,g in G.items():
    b=tuple(3*x%q for x in a)
    if b not in G:continue
    for s0 in g:
        for s2 in g:
            s1=tuple((-x-y)%q for x,y in zip(s0,s2))
            if s1 in G[b]:keys.append((a,b,s0,s1,s2))
print('compatible signature triples',len(keys),flush=True)
dirs=[v for v in P[1:] if next(x for x in v if x)==1]
lines=[]
for v in dirs:
    j=next(i for i,x in enumerate(v) if x)
    for p in P:
        if p[j]:continue
        lines.append(tuple(sorted(idx[tuple((p[i]+t*v[i])%q for i in range(3))] for t in range(q))))
rng=random.Random(5015);rng.shuffle(keys)
def dot(a,b):return sum(x*y for x,y in zip(a,b))%q
for run in range(int(sys.argv[1])):
    a,b,s0,s1,s2=keys[run%len(keys)]
    T=[rng.choice(G[a][s0]),rng.choice(G[b][s1]),rng.choice(G[a][s2])]
    S={idx[(*Q[x],z)] for z in range(3) for x in T[z]}
    L=[l for l in lines if S.isdisjoint(l)]
    sel=[Bool(f'l{i}') for i in range(len(L))]
    solver=Solver();solver.set(timeout=5000)
    for x in set(range(len(P)))-S:
        solver.add(PbEq([(sel[i],1) for i,l in enumerate(L) if x in l],1))
    for a in dirs:
        solver.add(Or(*(sel[i] for i,l in enumerate(L) if dot(a,P[l[0]])!=dot(a,P[l[1]]))))
    res=solver.check()
    print(run,res,'candidate lines',len(L),'singletons',sorted(S),flush=True)
    if res==sat:
        m=solver.model()
        selected=[l for i,l in enumerate(L) if bool(m.eval(sel[i]))]
        seen=set(S)
        for l in selected:
            assert seen.isdisjoint(l);seen.update(l)
        assert seen==set(range(len(P)))
        assert all(not set(l)<=S for l in lines)
        print('lines',selected,flush=True)
        print('coordinate lines',[[P[x] for x in l] for l in selected],flush=True)
        print('coordinate singleton set',[P[x] for x in sorted(S)],flush=True)
        with open('quintic-three-layer-witness.json','w') as f:
            json.dump({'lines':[[P[x] for x in l] for l in selected],'singletons':[P[x] for x in sorted(S)]},f)
        break
