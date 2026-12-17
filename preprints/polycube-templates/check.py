"""Reproduce both directions of the bounded template criterion."""

from itertools import combinations_with_replacement, combinations, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from confirm import verify, mvalue
from rule import test, occ

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    exe = Path(tmp) / "search"
    run(["c++", "-std=c++17", "-O3", here / "search.cpp", "-o", exe], check=True)
    result = run([exe], capture_output=True, check=True)
    assert result.stdout == (here / "expected.txt").read_bytes()
    assert sum(int(line.split()[-1]) for line in result.stderr.splitlines()) == 533867
necessary = set()
for line in result.stdout.splitlines():
    M, a, b, c, r = map(int, line.split())
    m = 12 + M % 6
    assert m in (16, 17) and M <= m
    necessary.add((m, a, b, c, r + (m - M) // 6))
assert len(necessary) == 198
cube = list(product(range(2), repeat=3))
for n in range(1, 9):
    for cells in combinations(cube, n):
        seen = {cells[0]}
        for _ in range(n):
            seen |= {
                p
                for p in cells
                if any(sum(abs(x - y) for x, y in zip(p, q)) == 1 for q in seen)
            }
        if len(seen) == n:
            assert mvalue(cells) not in (16, 17)
positive = verify(here / "witnesses.txt", 6)
rule = {
    (m, a, b, c, r)
    for m in (16, 17)
    for a, b, c in combinations_with_replacement(range(2, 7), 3)
    if c >= 3
    for r in range(3, 9)
    if test(m, a, b, c, r)
}
assert {t for t in necessary if t[3] >= 3} == rule == positive
assert len(rule) == 194
for m in [16, 17]:
    print(m, "absent at", [n for n in range(6, 501) if not occ(m, n)])
print("Verified 533867 terminal stacks and 194 connected templates.")
