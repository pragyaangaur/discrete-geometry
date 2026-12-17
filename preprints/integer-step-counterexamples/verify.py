"""Exact rational certificates. Run with assertions enabled."""
from itertools import combinations
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json

def det(rows):
    if not rows:return 1
    return sum((-1)**k*v*det([r[:k]+r[k+1:] for r in rows[1:]])
               for k,v in enumerate(rows[0]))

def check(row):
    data=json.loads(Path(__file__).with_name(row+'.json').read_text())
    l=data['lengths']
    p=data['points']
    D=data['scale']
    w=data['weights']
    q=data['root']
    assert len(l)==len(w)==7 and len(p)==8 and p[0]==[0]*4
    assert all(len(x)==4 for x in p)
    assert all(type(x) is int and x>0 for x in l+w+[D,q])
    assert all(type(a) is int for x in p for a in x)
    for x,y,L in zip(p,p[1:],l):
        assert sum((i-j)**2 for i,j in zip(x,y))==(D*L)**2
    vol=0
    faces=[]
    for I in combinations(range(1,8),4):
        sides=[det([p[i]+[1] for i in I+(j,)]) for j in range(8) if j not in I]
        if min(sides)>0 or max(sides)<0:
            vol+=abs(sides[0])
            faces.append(''.join(map(str,I)))
    assert faces=='1236 1267 1345 1356 2347 2367 3456 3467 4567'.split()
    a,b,c=(sum(prod(t) for t in combinations(w,k)) for k in (2,4,6))
    assert a>3*q and 3*q*q-2*a*q+b>0 and q**3+b*q<a*q*q+c
    E=sum(F(i*i,j) for i,j in zip(l,w))/4
    V=F(vol,D**4)
    upper2=E**4*F(c,q)
    assert V**2>upper2
    print(row, l, int(V*10**6), int((V**2/upper2-1)*10**9))
    return data,vol,E,(a,b,c)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for name in ['integer36','integer37','integer39','three1100']:check(name)
