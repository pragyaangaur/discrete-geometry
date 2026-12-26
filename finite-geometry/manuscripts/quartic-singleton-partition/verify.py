"""Independent verification of the GF(4) cube-hole affine partition."""
from itertools import product
import json
from pathlib import Path

# 0,1,2,3 encode 0,1,a,a+1, with a²=a+1.
POINTS = set(product(range(4), repeat=3))
S = set(product(range(2), repeat=3))
MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))


def line(a, v):
    return frozenset(tuple(x ^ MUL[t][y] for x, y in zip(a, v)) for t in range(4))


def dot(a, b):
    return MUL[a[0]][b[0]] ^ MUL[a[1]][b[1]] ^ MUL[a[2]][b[2]]


def main():
    data = json.loads(Path(__file__).with_name("witness.json").read_text())
    selected = [line(p, v) for p, v in zip(data["bases"], data["directions"], strict=True)]
    assert len(selected)==14
    seen = set(S)
    for l in selected:
        assert len(l)==4 and seen.isdisjoint(l)
        seen.update(l)
    assert seen==POINTS and len(S)==8
    normals = POINTS-{(0,0,0)}
    lines = {line(p, v) for p in POINTS for v in normals}
    planes = {frozenset(x for x in POINTS if dot(x, v)==c)
              for v in normals for c in range(4)}
    assert len(lines)==336 and len(planes)==84
    assert all(not l <= S for l in lines)
    assert all(any(len(H & l)==1 for l in selected) for H in planes)
    print("All 64 points partitioned into fourteen affine lines and eight singleton points.")
    print("All 336 lines checked; no entire line lies in the binary cube.")
    print("All 84 affine planes checked; every plane is crossed by a selected line.")


if __name__ == "__main__":
    main()
