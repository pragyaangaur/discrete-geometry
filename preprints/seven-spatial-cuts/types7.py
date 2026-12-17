"""Verify the cut reduction using integers, with no external dependencies."""
import json
from pathlib import Path
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
if not __debug__:
    raise RuntimeError("Enable assertions.")
E=range(7)
def ori(t):
    a,b,c=t
    return min((a,b,c),(b,c,a),(c,a,b))
def sphere_key(F):
    return min(tuple(sorted(ori(t) for t in G)) for G in (F,[x[::-1] for x in F]))
def trees():
    def rooted(t,i,p):
        return '('+''.join(sorted(rooted(t,j,i) for j in t[i] if j!=p))+')'
    d={}
    for p in product(*(range(i) for i in range(1,8))):
        t=[[] for _ in range(8)]
        for i,j in enumerate(p,1):t[i].append(j);t[j].append(i)
        d.setdefault(min(rooted(t,i,None) for i in range(8)),p)
    return list(d.values())
T=list(combinations(range(7),3))
def representatives():
 A={sphere_key([(0,1,2),(0,2,3),(0,3,1),(1,3,2)])}
 for n in range(4,9):
    def canonical(f):
        neigh={(a,b):c for t in f for a,b,c in (t,t[1:]+t[:1],t[2:]+t[:2])}
        def traverse(a,b,rev):
            labels={a:0,b:1}
            q=[(a,b),(b,a)]
            seen=set(q)
            for x,y in q:
                z=neigh[y,x] if rev else neigh[x,y]
                labels.setdefault(z,len(labels))
                for pair in ((x,z),(z,y)):
                    if pair not in seen:seen.add(pair);q.append(pair)
            assert len(labels)==n
            return tuple(sorted(ori(tuple(labels[i] for i in (t[::-1] if rev else t))) for t in f))
        return min(traverse(a,b,rev) for a,b in neigh for rev in range(2))
    A={canonical(f) for f in A}
    stack=list(A)
    while stack:
        F=stack.pop()
        D={(a,b):c for f in F for a,b,c in (f,f[1:]+f[:1],f[2:]+f[:2])}
        for (a,b),c in D.items():
            d=D[b,a]
            if a>b or (c,d) in D:continue
            G=canonical(list(set(F)-{ori((a,b,c)),ori((b,a,d))})+[(c,d,b),(d,c,a)])
            if G not in A:stack.append(G);A.add(G)
    print(n,len(A))
    yield from sorted(A)
    A={sphere_key(list(set(f)-{(a,b,c)})+[(a,b,n),(b,c,n),(c,a,n)]) for f in A for a,b,c in f}
if __name__=='__main__':
 d=list(representatives());print(len(trees()))
 with open('inputs.txt','w') as f:
    for p in trees():print(*p,file=f)
    for F in d:print(len(F),*(i for t in F for i in t),file=f)
