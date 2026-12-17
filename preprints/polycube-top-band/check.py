"""Exact independent hull checks for the two top-band constructions."""
from itertools import combinations
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'results/code'))
from item04_caps import hull6_3d,hull2

def witness(a,b,c,d):
    if d==0:
        return [(0,0,0),(a,0,0),(0,b,0),(0,0,c)]
    if d<=2:
        return [
                (0,0,0),(a-1,0,0),(a-1,-d,0),(0,b-d,0),
                (0,b-d,-1),(0,0,c-1),(-1,0,c-1)]
    t=d-3
    return [(0,0,0),(1,0,0),(1,t-b,0),(1,t-b,1-c),(0,t,0),(0,0,1),(1-a,0,1)]

def check(a,b,c,d):
    pts=witness(a,b,c,d)
    n=a+b+c+1
    if d==0:edges=[(0,1),(0,2),(0,3)]
    elif d<=2:edges=[(0,1),(1,2),(0,3),(3,4),(0,5),(5,6)]
    else:edges=[(0,1),(1,2),(2,3),(0,4),(0,5),(5,6)]
    cells=set()
    for i,j in edges:
        x=list(pts[i])
        cells.add(tuple(x))
        for k,t in enumerate(pts[j]):
            while x[k]!=t:
                x[k]+=1 if x[k]<t else -1
                cells.add(tuple(x))
    assert len(cells)==n,(a,b,c,d)
    assert [max(p[i] for p in cells)-min(p[i] for p in cells) for i in range(3)]==[a,b,c]
    v=hull6_3d(pts)
    w=sum(hull2([(p[i],p[j]) for p in pts]) for i,j in combinations(range(3),2))
    assert 3*w+v==3*(a*b+b*c+c*a)+a*b*c-d,(a,b,c,d,v,w)

def triples(n):
    q,r=divmod(n-1,3)
    if r==0:
        return [(q,q,q),(q-1,q,q+1)]
    if r==1:
        return [(q,q,q+1),(q-1,q+1,q+1),(q-1,q,q+2)]
    return [(q,q+1,q+1),(q,q,q+2)]+([(q-1,q+1,q+2)] if q>2 else [])

if __name__=='__main__':
    count=0
    for n in range(9,145):
        q,r=divmod(n-1,3)
        D=12 if n==9 else [2*q+7,3*q+11,3*q+13][r]
        scores=set()
        for a,c,b in triples(n):
            assert a+b+c+1==n and (a-1)*(c-1)*(b-2)>=2
            for d in range(b+4):
                check(a,b,c,d)
                scores.add(3*(a*b+b*c+c*a)+a*b*c-d)
                count+=1
        assert scores==set(range(max(scores)-D,max(scores)+1))
    print(count,'exact witnesses checked for 9 through 144 cells')
