from itertools import combinations_with_replacement
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys
from rule import allowed, witness

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "polycube-templates"))
from confirm import verify

if not __debug__:
    raise RuntimeError("Enable assertions")
if sys.argv[1:] != ["--tables-only"]:
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "search"
        run(["c++", "-O3", "-std=c++17", here / "search.cpp", "-o", exe], check=True)
        out = run([exe], capture_output=True, check=True)
        assert out.stdout == (here / "expected.txt").read_bytes()
        assert sum(int(l.split()[-1]) for l in out.stderr.splitlines()) == 3853970
        print("Checked 3853970 terminal stacks.")
upper = set()
for line in (here / "expected.txt").read_text().splitlines():
    M, a, b, c, r = map(int, line.split())
    assert M in (13, 19)
    upper.add((19, a, b, c, r + (19 - M) // 6))
assert len(upper) == 131
upper.remove((19, 2, 2, 2, 5))  # three sites cannot span three axes by unit steps
rule = {
    (19, a, b, c, r)
    for a, b, c in combinations_with_replacement(range(2, 8), 3)
    if c >= 3
    for r in range(4, 10)
    if allowed(a, b, c, r)
}
assert upper == rule == verify(here / "witnesses.txt", 7)
assert [n for n in range(12, 144) if not witness(n)] == [69, 81, 117, 141]
print("Checked both lists and 130 connected templates.")
from spectrum import occurs, missing19

for n in range(12, 10001):
    assert missing19(n) == (witness(n) is None), n
for m in (14, 16, 17, 19):
    print(m, [n for n in range(12, 144) if not occurs(n, m)])
