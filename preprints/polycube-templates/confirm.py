"""Verify connected witnesses by exact integer hull arithmetic."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "results/code"))
from item04_caps import mvalue


def vertices(points):
    p = sorted(points)

    def chain(q):
        s = []
        for x, y in q:
            while len(s) >= 2:
                i, j = s[-2]
                k, l = s[-1]
                if (k - i) * (y - j) > (l - j) * (x - i):
                    break
                s.pop()
            s.append((x, y))
        return s

    return set(chain(p) + chain(reversed(p)))


def verify(file, limit):
    seen = set()
    for line in open(file):
        m, a, b, c, r, *rows = map(int, line.split())
        assert len(rows) == c and all(0 < row < 1 << (a * b) for row in rows)
        cells = set()
        verts = []
        for z, row in enumerate(rows):
            p = {(x, y) for x in range(a) for y in range(b) if row >> (x + a * y) & 1}
            cells.update((x, y, z) for x, y in p)
            verts.extend((x, y, z) for x, y in vertices(p))
        assert len(cells) == a * b * c - r
        for i, d in enumerate((a, b, c)):
            counts = [sum(p[i] == j for p in cells) for j in range(d)]
            assert min(counts) > 0
            if d == limit:
                assert max(counts) * d == a * b * c
        todo = [next(iter(cells))]
        reached = set(todo)
        while todo:
            p = todo.pop()
            for i in range(3):
                for delta in [-1, 1]:
                    q = p[:i] + (p[i] + delta,) + p[i + 1 :]
                    if q in cells and q not in reached:
                        todo.append(q)
                        reached.add(q)
        assert cells == reached
        assert mvalue(verts) + 6 * (len(verts) - len(cells)) == m
        key = (m, a, b, c, r)
        assert key not in seen
        seen.add(key)
    return seen


if __name__ == "__main__":
    print(len(verify(sys.argv[1], int(sys.argv[2]))))
