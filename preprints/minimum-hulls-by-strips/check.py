"""Exact tests of the local hull transitions. No animal search is performed."""
from itertools import product
from random import Random


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def chain(points, sign):
    out = []
    for p in sorted(set(points)):
        while len(out) >= 2:
            a, b = out[-2:]
            if sign*(det(a,b)+det(b,p)+det(p,a)) > 0:
                break
            out.pop()
        out.append(p)
    return list(zip(out, out[1:]))


def cut(edges, x):
    return next((e for e in edges if e[0][0] < x < e[1][0]), None)


def transition(inside, left, right, i, j, sign):
    pts = list(inside)
    for edge in (left, right):
        if edge:
            if any(i < v[0] < j and v not in inside for v in edge):
                return None
            pts.extend(edge)
    es = chain(pts, sign)
    if cut(es, i) != left or cut(es, j) != right:
        return None
    return sign*sum(det(a,b) for a,b in es if i < a[0] < j)


def test(points, cuts, exhaustive):
    pts = sorted(points)
    assert len(set(x for x,y in pts)) == len(pts)
    assert all(x not in cuts for x,y in pts)
    twice = 0
    for sign in (1,-1):
        direct = chain(pts, sign)
        paths = {None: (1,0)}
        for i,j in zip(cuts,cuts[1:]):
            inside = [p for p in pts if i < p[0] < j]
            choices = [cut(direct,j)]
            if exhaustive and pts[0][0] < j < pts[-1][0]:
                choices = [(a,b) for a,b in product(pts,repeat=2) if a[0]<j<b[0]]
            new = {}
            for left,(count,value) in paths.items():
                for right in choices:
                    v = transition(inside,left,right,i,j,sign)
                    if v is not None:
                        old, _ = new.get(right,(0,0))
                        new[right] = old+count, value+v
            paths = new
        value = sign*sum(det(a,b) for a,b in direct)
        assert paths == {None: (1,value)}, (pts,cuts,sign,paths,value)
        twice += value
    assert twice >= 0
    return twice


if __name__ == '__main__':
    assert transition([(3,0)], ((-1,0),(1,-1)), None, 0, 4, 1) is None
    rng = Random(83)
    total = 0
    for ys in product(range(-1,2), repeat=6):
        total += test(list(zip([1,3,5,13,15,17],ys)),list(range(0,21,4)),True)
    for _ in range(200):
        points = [(x, rng.randrange(-400,401)) for x in rng.sample(range(1,400,2),12)]
        total += test(points,list(range(0,401,40)),True)
    for _ in range(100):
        points = [(x, rng.randrange(-5000,5001)) for x in rng.sample(range(1,2000,2),200)]
        total += test(points,list(range(0,2001,40)),False)
    print('929 exhaustive bridge tests and 100 direct replays passed. Twice-area sum', total)
