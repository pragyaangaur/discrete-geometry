"""Independent check of the ternary affine partition."""
from itertools import product

Q = 3
POINTS = set(product(range(Q), repeat=3))
BASES = ((0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(1,0,2),(2,0,2))
DIRECTIONS = ((1,1,1),(1,2,0),(0,1,0),(1,2,0),(1,0,2),(0,1,0),(0,1,1))
SINGLETONS = {(0,2,0),(0,2,1),(1,0,1),(1,2,0),(2,0,0),(2,0,1)}


def line(a, v):
    return frozenset(tuple((x + t*y) % Q for x,y in zip(a,v)) for t in range(Q))


def dot(a, b):
    return sum(x*y for x,y in zip(a,b)) % Q


def main():
    selected = [line(a,v) for a,v in zip(BASES,DIRECTIONS)]
    seen = set(SINGLETONS)
    for l in selected:
        assert len(l)==Q and seen.isdisjoint(l)
        seen.update(l)
    assert seen == POINTS and len(SINGLETONS)==6
    normals = POINTS - {(0,0,0)}
    all_lines = {line(a,v) for a in POINTS for v in normals}
    all_planes = {frozenset(x for x in POINTS if dot(x,a)==c)
                  for a in normals for c in range(Q)}
    assert len(all_lines)==117 and len(all_planes)==39
    assert all(not l <= SINGLETONS for l in all_lines)
    assert all(any(len(P & l)==1 for l in selected) for P in all_planes)
    print('All 27 points partitioned into seven lines and six singletons.')
    print('All 117 affine lines checked; no line consists only of singleton points.')
    print('All 39 affine planes checked; each meets some selected line in exactly one point.')


if __name__ == '__main__':
    main()
