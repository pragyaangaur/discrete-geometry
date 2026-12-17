"""Reproduce the finite reduction and check samples of the seven constructions."""
import subprocess
import sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / 'results' / 'code'))
from item04_caps import mvalue


def check(cells):
    reached = {next(iter(cells))}
    while True:
        more = {p for p in cells if any(sum(abs(a-b) for a,b in zip(p,q)) == 1
                                        for q in reached)}
        if more <= reached:
            break
        reached.update(more)
    assert reached == cells and mvalue(list(cells)) == 14, (len(cells), cells)


def box(a,b,h):
    return set(product(range(a), range(b), range(h)))


check(box(2,2,3) - {(1,0,0),(1,0,1),(1,0,2),(0,1,2)})
for h in (3,4,5):
    check(box(2,2,h) - {(1,1,1)} | {(0,0,h)})
    check({(x,y,z) for x,y,z in box(2,2,h) if z >= 2 or (x == 0 and y <= z)})
    check({(x,y,z) for x,y,z in box(2,3,h)
           if z >= 2 or (z == 1 and y >= 1) or (x,y) == (1,2)})
    for b in (2,3,4):
        check(box(3,b,h) - {(0,0,0)} - {(x,0,h-1) for x in range(3)})
        if b >= 3:
            check(box(2,b,h) - {(1,0,h-2),(1,0,h-1),(0,0,h-1),(1,1,h-1)})
            for a in (2,3):
                check(box(a,b,h) - {(0,0,0),(0,1,0),(0,0,1)})
for h in (2,3,4):
    check({(x,y,z) for x,y,z in box(3,3,h) if z or max(x,y) <= 1})
with TemporaryDirectory() as tmp:
    exe = Path(tmp) / 'boxes'
    subprocess.run(['c++','-std=c++17','-O3',str(here/'boxes.cpp'),'-o',str(exe)],check=True)
    run = subprocess.run([str(exe)],check=True,capture_output=True)
    assert run.stdout == (here/'expected.txt').read_bytes()
    assert sum(int(r.split()[-1]) for r in run.stderr.splitlines()) == 32413
print('Verified construction samples and 32413 terminal tests.')
