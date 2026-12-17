"""Rebuild labelled spheres by disk replacement, trees by Prüfer codes."""
from itertools import combinations,permutations,product
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
labels=range(7)
I=tuple(combinations(range(6),3))
def disks():
    # Grow the newest vertex into 1,2,3 adjacent triangles of a disk.
    S={tuple(combinations(range(4),3))}
    for n in range(4,8):
        print(n,len(S),flush=True)
        for pick in combinations(labels,n):
            for B in S:
                yield tuple(tuple(pick[i] for i in f) for f in B)
        if n==7:break
        V=set()
        for B in S:
            for h in (1,2,3):
                for patch in combinations(B,h):
                    pairs=Counter(e for f in patch for e in combinations(f,2))
                    bd=[e for e,j in pairs.items() if j==1]
                    if len(bd)!=h+2 or len(set(sum(bd,())))!=h+2:continue
                    G=set(B).difference(patch).union((a,b,n) for a,b in bd)
                    for i in range(n+1):
                        rel=list(range(n+1));rel[i],rel[n]=n,i
                        V.add(tuple(sorted(tuple(sorted(rel[v] for v in f)) for f in G)))
        S=V

def orient(B):
    # Propagate orientations across the dual graph.
    A=[B[0]];todo=set(B[1:])
    while todo:
        arcs={(x,y) for a,b,c in A for x,y in ((a,b),(b,c),(c,a))}
        for a,b,c in todo:
            edges={(a,b),(b,c),(c,a)}
            if arcs & edges:t=(a,c,b)
            elif any((y,x) in arcs for x,y in edges):t=(a,b,c)
            else:continue
            todo.remove((a,b,c));A.append(t);break
        else:raise ValueError
    arcs={(x,y) for a,b,c in A for x,y in ((a,b),(b,c),(c,a))}
    assert all((y,x) in arcs for x,y in arcs)
    return tuple(sorted(A))

def tree_id(edges):
    # Rooted distance strings, minimized over label choices with sorted degree.
    def visit(x,prev):
        return tuple(sorted(visit(i,x) for i in labels if i!=prev and frozenset((x,i)) in edges))
    return min(visit(i,None) for i in labels)
def trees():
    shapes=set()
    for code in product(labels,repeat=5):
        left=set(labels)
        edges=set()
        for x in range(5):
            a=min(left-set(code[x:]));left.remove(a)
            edges.add(frozenset((a,code[x])))
        edges.add(frozenset(left))
        shapes.add(tree_id(edges))
    print('shapes',len(shapes),flush=True)
    for root in shapes:
        p=[]
        def walk(t,a):
            for child in t:
                p.append(a)
                walk(child,len(p))
        walk(root,0)
        yield tuple(p)

def masks(B):
    verts=set(sum(B,()))
    D={v:{v} for v in verts}
    for f in B:
        for a in f:D[a].update(f)
    good=set()
    for bits in range(1,127):
        U={a for a in verts if bits>>a&1}
        if not U:continue
        q={min(U)}
        for _ in range(6):
            r=set().union(*(D[a] for a in q))&U
            if r==q:break
            q=r
        if U==q:good.add(bits)
    return good

def arrays():
    S=[(orient(B),masks(B)) for B in disks()]
    for p in sorted(trees()):
        # Use labels from the increasing parent enumeration of Paper 058.
        target=tree_id({frozenset((a,i)) for i,a in enumerate(p,1)})
        p=next(q for q in product(*(range(i) for i in range(1,7))) if tree_id({frozenset((a,i)) for i,a in enumerate(q,1)})==target)
        v=[set()]
        for i,a in enumerate(p):v.append(v[a]|{i})
        side={sum(1<<a for a in labels if j in v[a]) for j in range(6)}
        need=side|{127-x for x in side}
        @lru_cache(None)
        def coeff(f):
            # Expand multilinearly by choosing one path edge per vertex.
            C=Counter()
            for t in product(*(v[a] for a in f)):
                if len(set(t))==3:
                    a,b,c=sorted(t)
                    C[a,b,c]+=1 if t in ((a,b,c),(b,c,a),(c,a,b)) else -1
            return tuple(C[t] for t in I)
        for F,good in S:
            if need<=good:yield p,F,tuple(map(sum,zip(*(coeff(f) for f in F))))
