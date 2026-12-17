"""Independent exact hull checks, including degenerate endpoint cases."""
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'results/code'))
from item04_caps import hull2, hull6_3d


def check(a,b,c,h,u,t):
    B,Y = b-t,c-1
    p = [(u,0,0),(0,0,0),(0,-B,0),(0,-B,-Y),(u,t,0),(h,0,0),(h,0,1),(a,0,1)]
    areas = [hull2([(v[i],v[j]) for v in p]) for i,j in combinations(range(3),2)]
    assert areas == [a*b,a*c-h,b*c]
    assert hull6_3d(p) == a*b*c-min(t*(a-h)*Y,(h-u)*b+u*t)


if __name__ == '__main__':
    rng = Random(17)
    for _ in range(10000):
        a,b,c = (rng.randint(2,200) for i in range(3))
        h = rng.randint(1,a*(c-1)//c)
        u = rng.choice([1,h,rng.randint(1,h)])
        t = rng.choice([0,b,rng.randint(1,b-1)])
        check(a,b,c,h,u,t)
    print('10000 exact geometry checks passed')
