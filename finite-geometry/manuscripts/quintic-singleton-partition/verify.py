"""Independent verification of the quintic 15-singleton partition."""
from itertools import product
from pathlib import Path
import json

Q=5
POINTS=set(product(range(Q),repeat=3))
NORMALS=POINTS-{(0,0,0)}


def line(p,v):
    return frozenset(tuple((a+t*b)%Q for a,b in zip(p,v)) for t in range(Q))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%Q


def main():
    data=json.loads(Path(__file__).with_name("witness.json").read_text())
    S={tuple(x) for x in data["singletons"]}
    selected=[frozenset(map(tuple,l)) for l in data["lines"]]
    assert len(S)==15 and len(selected)==22
    seen=set(S)
    for l in selected:
        assert len(l)==Q and seen.isdisjoint(l)
        p,v=sorted(l)[:2]
        v=tuple((b-a)%Q for a,b in zip(p,v))
        assert line(p,v)==l
        seen.update(l)
    assert seen==POINTS
    all_lines={line(p,v) for p in POINTS for v in NORMALS}
    all_planes={frozenset(x for x in POINTS if dot(a,x)==c) for a in NORMALS for c in range(Q)}
    assert len(all_lines)==775 and len(all_planes)==155
    assert all(not l<=S for l in all_lines)
    assert all(any(len(H&l)==1 for l in selected) for H in all_planes)
    for i,j,k in product(range(4),repeat=3):
        if i+j+k<=3:
            assert sum(pow(x,i,Q)*pow(y,j,Q)*pow(z,k,Q) for x,y,z in S)%Q==0
    print("All 125 points partitioned into 22 lines and 15 singletons.")
    print("All 775 lines and 155 planes checked; the partition is irreducible.")
    print("All singleton moments of total degree at most three vanish.")


if __name__=="__main__":
    main()
