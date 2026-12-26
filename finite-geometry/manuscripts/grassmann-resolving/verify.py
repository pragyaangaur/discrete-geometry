"""Exhaustively verify the supplied 43-line Grassmann resolving set."""
from pathlib import Path

points = range(1,128)
lines = [(a,b,a^b) for a in points for b in range(a+1,128) if a^b>b]
assert len(lines) == len(set(lines)) == 2667
source = [tuple(map(int,row.split())) for row in Path(__file__).with_name("witness.txt").read_text().splitlines()]
assert len(source) == len(set(source)) == 43 and set(source) <= set(lines)

def distance(l,m):
    return 0 if l == m else 1 if set(l)&set(m) else 2

signatures = {tuple(distance(l,r) for r in source) for l in lines}
assert len(signatures) == len(lines)
print(f"{len(source)} resolving lines; {len(lines)} graph vertices and distinct distance signatures")
