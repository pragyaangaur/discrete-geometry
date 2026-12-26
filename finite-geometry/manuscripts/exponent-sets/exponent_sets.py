"""Exact enumeration of normalized exponent sets with each positive difference used at most twice."""
from collections import Counter
import sys

def find(k, M):
    counts=[0]*(M+1)
    path=[0]
    nodes=0
    def visit():
        nonlocal nodes
        nodes+=1
        if len(path)==k: return tuple(path)
        for x in range(path[-1]+1, M-(k-len(path)-1)+1):
            diff=[x-y for y in path]
            if any(counts[d]>=2 for d in diff): continue
            for d in diff: counts[d]+=1
            path.append(x)
            result=visit()
            if result is not None: return result
            path.pop()
            for d in diff: counts[d]-=1
        return None
    return visit(),nodes

for k in range(3,int(sys.argv[1])+1):
    M=(k*(k-1)+3)//4
    while True:
        witness,nodes=find(k,M)
        print(k,M,nodes,witness,flush=True)
        if witness is not None:
            counts=Counter(x-y for x in witness for y in witness if x>y)
            assert len(witness)==k and witness[0]==0 and max(counts.values())<=2
            break
        M+=1
