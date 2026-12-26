"""Find one-deletion hitting sets in the binary insertion covering problem."""
import sys
from pathlib import Path
import z3

def delete(t,i): return (t % (1<<i)) | ((t>>(i+1))<<i)
for n,k in [(3,4),(4,6),(5,12),(6,20),(7,40)]:
    words=1<<n
    clause=[sorted({delete(t,i) for i in range(n+1)}) for t in range(2*words)]
    x=[z3.Bool(f'x{j}') for j in range(words)]
    solver=z3.Solver();solver.set(timeout=120000)
    for c in clause: solver.add(z3.Or(*[x[j] for j in c]))
    solver.add(z3.PbLe([(a,1) for a in x],k))
    res=solver.check();print(n,k,res,flush=True)
    if res==z3.sat:
        m=solver.model();code=[j for j in range(words) if z3.is_true(m.eval(x[j]))]
        assert all(set(c)&set(code) for c in clause)
        Path(f'/private/tmp/kurz-new-campaign/insertion{n}.txt').write_text(' '.join(map(str,code))+'\n')
        print('code',code,'bitmask',sum(1<<j for j in code),flush=True)
