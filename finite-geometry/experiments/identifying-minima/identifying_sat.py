"""Exact hitting-set encoding for identifying codes in H(3,q)."""
from itertools import combinations, product
import sys
from pathlib import Path
import z3

q, k, limit_ms = map(int, sys.argv[1:4])
vertices = list(product(range(q), repeat=3))
variables = [z3.Bool(f"c_{i}") for i in range(len(vertices))]
nb = [frozenset(j for j,w in enumerate(vertices) if sum(a != b for a,b in zip(v,w)) <= 1) for v in vertices]
clauses = set(nb) | {a ^ b for a,b in combinations(nb, 2)}
# If one required hitting set contains another, retaining the smaller one suffices.
minimal = []
for c in sorted(clauses, key=lambda c: (len(c), tuple(sorted(c)))):
    if not any(d <= c for d in minimal):
        minimal.append(c)
solver = z3.Solver()
solver.set(timeout=limit_ms)
for clause in minimal:
    solver.add(z3.Or(*[variables[i] for i in sorted(clause)]))
solver.add(z3.PbLe([(x,1) for x in variables], k))
# Vertex transitivity permits an arbitrary codeword to be relabeled as 000.
solver.add(variables[0])
print(f"q={q} k={k} variables={len(variables)} minimal_clauses={len(minimal)}", flush=True)
status = solver.check()
print(f"solver={status}", flush=True)
if status == z3.sat:
    model = solver.model()
    code = [vertices[i] for i,x in enumerate(variables) if z3.is_true(model.eval(x))]
    witness = " ".join("".join(map(str,w)) for w in code)
    Path(sys.argv[4]).write_text(witness+"\n")
    print(witness)
elif status == z3.unknown:
    print(solver.reason_unknown())
