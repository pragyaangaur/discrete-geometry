"""Check geometric inputs from the exact integer witnesses in Papers 122 and 124."""
from pathlib import Path
from math import isqrt
root=Path(__file__).resolve().parent.parent
def file(d):
    folder='paths-beyond-convex-curves' if d<8 else 'higher-curve-comparisons'
    name='steps%d.txt'%d if d<11 else 'loop-steps10.txt'
    return root/folder/name
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def check(path,d,m,g,f,a,c,t,n):
    rows=[list(map(int,l.split())) for l in path.read_text().splitlines()]
    K=10**6
    if d<11:
        assert n*len(rows)<=99999
        assert all(999990**2<=dot(v,v)<=K**2 for v in rows)
    else:
        assert n==2000
        assert all(2500*dot(v,v)>=1000000025**2 for v in rows)
    def cost(x,y):
        assert dot(x,y)>0
        den=K*K if d<11 else (isqrt(dot(x,x))+1)*(isqrt(dot(y,y))+1)
        return K-isqrt((K*K+K*K*dot(x,y)//den)//2)
    h=[cost(x,y) for x,y in zip(rows,rows[1:])]
    assert sum(h)==c and max(h)==t
    L=(1000*m-a)*n
    assert f*c<=a*K and f*t<1000*K
    assert L>200000000 and f*(L-200000000)>=1000*L
    assert 10000*(1000*m)**d<g*(1000*m-a)**d
    print(d,m,c,t,n)
cases=[
(6,1400,10010,1160,231,198563,7021,99999//94),
(7,400,10110,1440,615,425625,13347,99999//60),
(8,800,10090,1140,886,776450,26545,99999//48),
(9,1100,10100,1100,1200,1084351,33681,99999//45),
(10,825,10180,1125,1450,1284863,35024,99999//44),
(11,60000,10003,1010,1620,1596027,42300,2000)]
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for row in cases:check(file(row[0]),*row)
