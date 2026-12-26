"""Enumerate potential ten-singleton sets on two parallel planes in AG(3,5)."""
from itertools import combinations, product
from collections import defaultdict
q=5
P=list(product(range(q),repeat=2))
mon2=[(i,j) for i in range(3) for j in range(3-i)]
mon3=[(i,3-i) for i in range(4)]
vals={d:[pow(x,d[0],q)*pow(y,d[1],q)%q for x,y in P] for d in mon2+mon3}
lines={frozenset(P.index(((a[0]+t*v[0])%q,(a[1]+t*v[1])%q)) for t in range(q)) for a in P for v in P[1:]}
groups=defaultdict(list)
for S in combinations(range(25),5):
    if frozenset(S) in lines:continue
    if any(sum(vals[d][x] for x in S)%q for d in mon2):continue
    sig=tuple(sum(vals[d][x] for x in S)%q for d in mon3)
    groups[sig].append(S)
print('nonline five-point sets with all degree-two moments',sum(map(len,groups.values())),'signatures',len(groups))
count=0
witness=None
for sig, sets in groups.items():
    other=groups.get(tuple(-x%q for x in sig),[])
    count+=len(sets)*len(other)
    if other and witness is None:
        witness=(sets[0],other[0])
print('two-plane pairs with degree-three moments',count)
assert sum(map(len,groups.values())) == 0
if witness:
    A,B=witness
    points=[(*P[x],0) for x in A]+[(*P[x],1) for x in B]
    print('example',points)
    print('signature',tuple(sum(vals[d][x] for x in A)%q for d in mon3))
    raise AssertionError('noncollinear quintic layers unexpectedly found')
