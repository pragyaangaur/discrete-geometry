"""Count balanced tree partitions and compute cyclic obstruction volumes exactly."""
from itertools import combinations, permutations
from functools import lru_cache

def paths(tree):
    # Each mask records the edges of one simple path.
    roots = [0]
    for i,parent in enumerate(tree):
        roots.append(roots[parent] | (1 << i))
    return sorted({x ^ y for x in roots for y in roots}, key=int.bit_count)

def graph(tree):
    g = [[] for _ in range(len(tree)+1)]
    for i,p in enumerate(tree):
        g[i+1].append((p,i))
        g[p].append((i+1,i))
    return g

def canonical(g, colors):
    def rec(v,p):
        return tuple(sorted((colors[e],rec(w,v)) for w,e in g[v] if w!=p))
    return min(rec(v,-1) for v in range(len(g)))

def trees(n):
    reps = [()]
    for m in range(1,n):
        new = {}
        for tree in reps:
            for p in range(m):
                t=tree+(p,)
                new[canonical(graph(t),[0]*m)]=t
        reps=new.values()
    return reps

def parts(mask,sizes):
    if not sizes:
        yield ()
        return
    first=mask & -mask
    rest=[1<<i for i in range(mask.bit_length()) if (1<<i)&(mask-first)]
    for size in set(sizes):
        tail=list(sizes)
        tail.remove(size)
        for extra in combinations(rest,size-1):
            block=first+sum(extra)
            for suffix in parts(mask^block,tail):
                yield (block,)+suffix

def count(n,d):
    q,r=divmod(n-1,d)
    sizes=[q+1]*r+([q]*(d-r) if q else [])
    total=0
    for tree in trees(n):
        g=graph(tree)
        ps=paths(tree)
        @lru_cache(None)
        def span(block):
            return next((p for p in ps if p&block==block),None)
        keys=set()
        for blocks in parts((1<<(n-1))-1,sizes):
            spans=[span(b) for b in blocks]
            if None in spans: continue
            remaining=(1<<(n-1))-1
            while remaining:
                for b,p in zip(blocks,spans):
                    if p&remaining==b:
                        remaining ^= b
                        break
                else: break
            if remaining: continue
            labels=[next(i for i,b in enumerate(blocks) if b&(1<<e)) for e in range(n-1)]
            key=min(canonical(g,[perm[i] for i in labels]) for perm in permutations(range(len(blocks))))
            keys.add(key)
        total+=len(keys)
    return total

def det(rows):
    if not rows: return 1
    return sum((-1)**j*a*det([r[:j]+r[j+1:] for r in rows[1:]])
               for j,a in enumerate(rows[0]) if a)

def cycle(m):
    unit=[tuple(int(i==j) for j in range(m)) for i in range(m)]
    pts=unit+[tuple(x-y for x,y in zip(unit[i],unit[(i+1)%m])) for i in range(m)]
    vol=0
    for rows in combinations(pts,m):
        D=det(rows)
        if not D: continue
        y=[det([r[:i]+(1,)+r[i+1:] for r in rows]) for i in range(m)]
        dots=[sum(a*b for a,b in zip(y,p)) for p in pts]
        if all(z*D<=D*D for z in dots):
            assert dots.count(D)==m
            vol+=abs(D)
    return vol

if __name__=='__main__':
    for m in range(2,8):
        v=cycle(m)
        assert v==2**m-1
        print('cycle',m,v,flush=True)
    for d,table in [(3,[1,1,1,2,9,31,48,260,532,381,2035,3652]),(4,[1,1,1,2,3,27,165,561])]:
        for n,expected in enumerate(table,1):
            v=count(n,d)
            print('dimension',d,'size',n,'count',v,flush=True)
            assert v==expected
