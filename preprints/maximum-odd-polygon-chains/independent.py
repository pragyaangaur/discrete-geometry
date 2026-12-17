"""Independent enumeration by reducing ternary words modulo primitive roots."""
from itertools import product
from math import gcd
from certificate import patterns

def ramanujan(n,d):
    a=1
    for p in (3,5,7,11,13):
        if n%p==0:
            a*= (p-1 if d%p==0 else -1)
    return a

def audit(r):
    # Gram of all primitive Fourier rows. Integer nullspace via fraction-free elimination.
    m = (r+1)//2
    rows = [[ramanujan(r,i-j) for i in range(m)] for j in range(m)]
    pivots=[]
    for col in range(m):
        k=len(pivots)
        j=next((j for j in range(k,m) if rows[j][col]),None)
        if j is None: continue
        rows[j],rows[k]=rows[k],rows[j]
        a=rows[k][col]
        for u in range(m):
            b=rows[u][col]
            if u==k or not b: continue
            y=[a*x-b*t for x,t in zip(rows[u],rows[k])]
            g=gcd(*y) or 1
            rows[u]=[x//g for x in y]
        pivots.append(col)
    free=[j for j in range(m) if j not in pivots]
    found=set()
    for vals in product((-1,0,1),repeat=len(free)):
        if not any(vals): continue
        x=[0]*m
        for j,t in zip(free,vals): x[j]=t
        for i,p in enumerate(pivots):
            y=-sum(rows[i][j]*x[j] for j in free)
            if y not in (0,rows[i][p],-rows[i][p]): break
            x[p]=y//rows[i][p]
        else: found.add(tuple(x))
    assert found==set(map(tuple,patterns(r)))
    print(r,'rank',len(pivots),'patterns',len(found))

if __name__=='__main__':
    for r in (105,165,195): audit(r)
