"""Exact restricted replacement of two or three of the source's 43 lines.

Hitting-set model: a candidate new line distinguishes a pair if it meets
exactly one of the pair or equals either member. Every collision among the
fixed lines must be hit by a new line. This explores only local replacements.
"""
from itertools import combinations
from pathlib import Path
import sys

lines=[(a,b,a^b) for a in range(1,128) for b in range(a+1,128) if a^b>b]
ids={tuple(l):i for i,l in enumerate(lines)}
pairs=[tuple(map(int,r.split())) for r in Path(sys.argv[1]).read_text().splitlines()]
source=[ids[tuple(sorted(p))] for p in pairs]
line_sets=list(map(set,lines))
adj=[]
for a in line_sets:
    m=0
    for j,b in enumerate(line_sets):
        if a&b:m|=1<<j
    adj.append(m)
signatures=[sum(1<<j for j,r in enumerate(source) if (adj[i]>>r)&1) for i in range(len(lines))]
source_index={r:j for j,r in enumerate(source)}
allmask=(1<<len(lines))-1
source_mask=(1<<len(source))-1

def collisions(removed):
    keep=source_mask ^ sum(1<<r for r in removed)
    groups={}
    for i,m in enumerate(signatures):
        if i in source_index and (keep>>source_index[i])&1: continue
        groups.setdefault(m&keep,[]).append(i)
    return [((adj[a]^adj[b])|1<<a|1<<b) for group in groups.values() if len(group)>1 for a,b in combinations(group,2)]

def solve(clauses,allowed,k):
    if not clauses:return []
    if k==0:return None
    clauses=[m&allowed for m in clauses]
    if any(not m for m in clauses):return None
    if k==1:
        intersection=allowed
        for m in clauses:intersection&=m
        return [intersection.bit_length()-1] if intersection else None
    smallest=min(clauses,key=int.bit_count)
    while smallest:
        bit=smallest&-smallest;smallest-=bit
        left=[m for m in clauses if not m&bit]
        result=solve(left,allowed^bit,k-1)
        if result is not None:return [bit.bit_length()-1]+result
    return None

for r in map(int,sys.argv[3:]):
    checked=0
    for deleted in combinations(range(43),r):
        fixed=[v for i,v in enumerate(source) if i not in deleted]
        allowed=allmask ^ sum(1<<x for x in fixed)
        answer=solve(collisions(deleted),allowed,r-1)
        checked+=1
        if answer is not None:
            out=[*fixed,*answer]
            print(f"found after {checked} deletions of size {r}",flush=True)
            Path(sys.argv[2]).write_text('\n'.join(' '.join(map(str,lines[i])) for i in out)+'\n')
            sys.exit(0)
        if checked%1000==0:print(f"deleted {r}, checked {checked}",file=sys.stderr,flush=True)
    print(f"No witness for {r}-deletions in {checked} restricted models",flush=True)
