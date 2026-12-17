"""Exact support tests in coordinates (x/sqrt(3), y, z)."""
from fractions import Fraction as F
from itertools import combinations
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def dot(x,y):
    return 3*x[0]*y[0]+x[1]*y[1]+x[2]*y[2]
def cross(x,y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def test(m,H=256):
    assert m>=4 and H>=256
    A,E,O=(-1,0,-1),(1,0,-1),(0,0,0)
    points={}
    for b in range(3):
        for j in range(m):
            i=3*j+b
            if b==0 and j<2:i=3-i
            t=F(i-3,3*m)
            w=1+2*b+F(j,m)
            points[i]=(w*(1+t*t)-1,w*t,H*w-1)
    path=[O]+list(points.values())
    edges=[sub(v,u) for u,v in zip(path,path[1:])]
    assert all(dot(v,w)>0 for v,w in combinations(edges,2))
    assert all(dot(v,a)<0 for v in edges for a in (A,E))
    assert all(16*(3*x*x+y*y)<z*z for x,y,z in edges)
    rays=[sub(v,A) for v in list(points.values())+[E]]
    # Consecutive supporting pairs through A, with their actual signs.
    def ray(i):return sub(points[i],A) if i!=-1 else sub(E,A)
    total=0
    for i,j in [(-1,0)]+[(i,i+1) for i in range(3*m-1)]+[(3*m-1,-1)]:
        u,v=ray(i),ray(j)
        n=cross(u,v)
        signs=[sum(a*b for a,b in zip(n,w)) for w in rays if w!=u and w!=v]
        assert max(signs)<0
        total+=int(i>=0 and i%3==1 and j>=0)
    assert total==m
    a,b=edges[m],edges[2*m]
    assert cross(a,b)[0]>=H
    print(m,total,cross(a,b)[0])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    for m in (4,5,9,20,64):test(m)
