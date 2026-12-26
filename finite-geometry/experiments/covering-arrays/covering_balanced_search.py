"""Search for a complement-closed 52-row strength-five binary array on eight columns."""
from itertools import combinations
from pathlib import Path
import sys
import z3

# Each orbit {r, r XOR 255} contributes exactly one 1 in each column.
reps = range(128)
x = [z3.Bool(f"r_{i}") for i in reps]
solver = z3.Solver()
solver.set(timeout=int(sys.argv[1]))
solver.add(z3.PbEq([(v,1) for v in x],26),x[0])
for cols in combinations(range(8),5):
    mask=sum(1<<i for i in cols)
    for bits in range(1<<4):
        pattern=sum(((bits>>j)&1)<<i for j,i in enumerate(cols))
        # Each projection pattern is paired with its complement.
        solver.add(z3.Or(*[x[r] for r in reps if r&mask in (pattern,mask^pattern)]))
print("variables=128, 896 covering clauses and exact 26 orbits",flush=True)
status=solver.check();print(status,flush=True)
if status==z3.sat:
    model=solver.model();rows=[v for r in reps if z3.is_true(model.eval(x[r])) for v in (r,r^255)]
    assert len(rows)==52
    Path(sys.argv[2]).write_text(' '.join(map(str,sorted(rows)))+'\n')
    print(sorted(rows))
elif status==z3.unknown:
    print(solver.reason_unknown(),flush=True)
