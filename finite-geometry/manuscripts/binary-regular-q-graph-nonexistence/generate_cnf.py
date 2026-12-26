"""Generate CNF for a binary 4-regular q-graph invariant under a specified linear map.

Each representative neighbourhood is the common kernel of two independent
linear forms. No canonical ordering of the two forms is imposed.
"""
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import sys

# Allowed actions: order 3 on three 2-space blocks / two blocks / one block,
# or order 7 on a 3-space, fixing the complementary coordinates.
kind=sys.argv[1]
if kind in ('1','1norm'):
    order=1
    def g(x):return x
elif kind in ('3x1','3x2','3x3'):
    blocks=int(kind[-1])
    order=3
    fixed_mask=127 ^ ((1<<(2*blocks))-1)
    def g(x):
        y=x&fixed_mask
        for i in range(0,2*blocks,2):
            a=(x>>i)&1;b=(x>>(i+1))&1
            y|=b<<i;y|=(a^b)<<(i+1)
        return y
elif kind in ('2x1','2x2','2x3'):
    blocks=int(kind[-1])
    order=2
    def g(x):
        y=x
        for i in range(0,2*blocks,2):
            if x & (1<<(i+1)):y^=1<<i
        return y
elif kind in ('7x1','7x2same','7x2mixed'):
    blocks=1 if kind=='7x1' else 2
    order=7
    fixed_mask=127 ^ ((1<<(3*blocks))-1)
    def g(x):
        y=x&fixed_mask
        for i in range(0,3*blocks,3):
            z=(x>>i)&7
            modulus=5 if kind=='7x2mixed' and i==3 else 3
            y|=(((z<<1)&7)^(modulus if z&4 else 0))<<i
        return y
elif kind in ('5x1','31x1','127x1'):
    n,modulus,order={'5x1':(4,15,5),'31x1':(5,5,31),'127x1':(7,3,127)}[kind]
    mask=(1<<n)-1
    def g(x):
        z=x&mask
        return (x&(127^mask))|(((z<<1)&mask)^(modulus if z&(1<<(n-1)) else 0))
else:raise ValueError(kind)

@lru_cache(None)
def advance(x,t):
    for _ in range(t):x=g(x)
    return x

orbit={}
for x in range(1,128):
    assert advance(x,order)==x
    r=min(advance(x,t) for t in range(order))
    t=next(t for t in range(order) if advance(r,t)==x)
    orbit[x]=(r,t)
reps=sorted(set(r for r,_ in orbit.values()))
clauses=[]; nvar=0
def new():
    global nvar
    nvar+=1
    return nvar

def emit(*c):
    clauses.append(tuple(c))

false=new();emit(-false)
a={r:tuple(new() for _ in range(7)) for r in reps}
b={r:tuple(new() for _ in range(7)) for r in reps}
@lru_cache(None)
def xor(x,y):
    if x==false:return y
    if y==false:return x
    z=new()
    emit(-x,-y,-z);emit(x,y,-z);emit(-x,y,z);emit(x,-y,z)
    return z

@lru_cache(None)
def parity(v,mask):
    if not mask:return false
    bit=mask&-mask
    return xor(v[bit.bit_length()-1],parity(v,mask^bit))

@lru_cache(None)
def adj(r,y):
    p=parity(a[r],y);q=parity(b[r],y);z=new()
    # z iff both parities are zero.
    emit(-z,-p);emit(-z,-q);emit(z,p,q)
    return z

def eq(x,y):
    if x!=y:emit(-x,y);emit(x,-y)

def adj_any(x,y):
    r,t=orbit[x]
    return adj(r,advance(y,(order-t)%order))

def conjunction(lits):
    z=new()
    for lit in lits:emit(-z,lit)
    emit(z,*(-lit for lit in lits))
    return z

def less(x,y):
    terms=[]
    for i in range(7):
        lits=[-x[i],y[i]]+[-xor(x[j],y[j]) for j in range(i+1,7)]
        terms.append(conjunction(lits))
    emit(*terms)

for r in reps:
    emit(*a[r]);emit(*b[r]);emit(*(xor(x,y) for x,y in zip(a[r],b[r])))
    emit(adj(r,r))
    if kind=="1norm":
        less(a[r],b[r]);less(b[r],tuple(xor(x,y) for x,y in zip(a[r],b[r])))
if kind=="1norm":
    for i in range(7):
        emit(a[1][i] if (32>>i)&1 else -a[1][i])
        emit(b[1][i] if (64>>i)&1 else -b[1][i])
    if g(r)==r:
        for y in range(1,128):eq(adj(r,y),adj(r,g(y)))

pairs={min(tuple(sorted((advance(x,t),advance(y,t)))) for t in range(order))
       for x,y in combinations(range(1,128),2)}
for x,y in sorted(pairs):eq(adj_any(x,y),adj_any(y,x))
path=Path(sys.argv[2])
with path.open('w') as f:
    f.write(f'c qgraph {kind} reps {len(reps)} pair-orbits {len(pairs)}\n')
    f.write(f'p cnf {nvar} {len(clauses)}\n')
    for c in clauses:f.write(' '.join(map(str,c))+' 0\n')
print(kind,'reps',len(reps),'pair-orbits',len(pairs),'variables',nvar,'clauses',len(clauses),path)
