"""Exact restricted replacement search for a smaller binary insertion cover."""
from itertools import combinations
from pathlib import Path
import sys

n=int(sys.argv[1]);source=list(map(int,Path(sys.argv[2]).read_text().split()));N=1<<n;T=2*N

def delete(t,i):return t%(1<<i)+(t>>(i+1))*(1<<i)
deletions=[tuple(sorted({delete(t,i) for i in range(n+1)})) for t in range(T)]
coverage=[0]*N
for t,ds in enumerate(deletions):
    for w in ds:coverage[w]|=1<<t
full=(1<<T)-1

def search(uncovered, allowed,k):
    if uncovered==0:return []
    if k==0:return None
    # Every solution must choose a deletion word for the first uncovered target.
    t=(uncovered&-uncovered).bit_length()-1
    for w in deletions[t]:
        if w not in allowed:continue
        result=search(uncovered&~coverage[w],allowed-{w},k-1)
        if result is not None:return [w]+result
    return None

for r in map(int,sys.argv[4:]):
    count=0
    for deleted in combinations(source,r):
        fixed=set(source)-set(deleted); mask=0
        for w in fixed:mask|=coverage[w]
        result=search(full^mask,set(range(N))-fixed,r-1)
        count+=1
        if result is not None:
            code=sorted(fixed|set(result));Path(sys.argv[3]).write_text(' '.join(map(str,code))+'\n')
            print('found',len(code),'after',count,'deletions of',r,flush=True);sys.exit(0)
        if count%100000==0:print(r,count,flush=True)
    print('no witness at deletion size',r,'in',count,'restricted models',flush=True)
