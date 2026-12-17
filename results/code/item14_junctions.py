"""Audit the local skeleton and the four normal forms on small maximum figures."""
from collections import Counter
from item05_bk import edge_class
from item06_claimC import nbrs
from item14_small import area, equality

if not __debug__:
    raise RuntimeError("enable assertions")


def turns(w):
    return sum(a != c for a,c in zip(w, w[2:]))


def skeleton(s):
    adj = {p: set(nbrs(p)) & s for p in s}
    branches = {p for p in s if len(adj[p]) == 3}
    assert len(branches) <= 2

    def segment(p,q):
        w = [edge_class(p,q)]
        while len(adj[q]) == 2:
            p,q = q,next(iter(adj[q]-{p}))
            w.append(edge_class(p,q))
        return q,w

    if not branches:
        p = next(p for p in s if len(adj[p]) == 1)
        _,w = segment(p,next(iter(adj[p])))
        assert turns(w) == 2
        return 'path'
    bent = 0
    for p in branches:
        words = [segment(p,q) for q in adj[p]]
        spins = {(w[1]-w[0])%3 for _,w in words if len(w) >= 2}
        y = len(spins) <= 1
        t = False
        for i,(q,w) in enumerate(words):
            if q in branches:
                assert turns(w) == 0
            else:
                assert turns(w) <= 1
                bent += turns(w)
                if len(w) == 1:
                    u,v = [other for j,(_,other) in enumerate(words) if i != j]
                    if turns(u[:2][::-1]+v[:2]) == 0:
                        t = True
        assert y or t
    if len(branches) == 1:
        return ['tripod0','tripod1','tripod2'][bent]
    assert bent <= 1
    return ['double0','double1'][bent]


def audit():
    from itertools import combinations
    from item06_claimC import canon
    levels = {1:[{(0,0,0)}], 2:[{(0,0,0),(0,0,1)}]}
    columns = ['path','tripod0','tripod1','tripod2','double0','double1']
    print('n',*columns)
    for n in range(3,21):
        reps = {}
        for r in (2,3):
            for s in levels.get(n-r,[]):
                for base in s:
                    for x in nbrs(base):
                        if x in s or set(nbrs(x)) & s != {base}:
                            continue
                        for tips in combinations(set(nbrs(x))-{base}, r-1):
                            u = s | {x,*tips}
                            if equality(u):
                                reps[canon(u)] = u
        levels[n] = list(reps.values())
        if n >= 13:
            counts = Counter(skeleton(s) for s in levels[n]
                             if area(s) == (n*n+10*n+4)//12)
            print(n,*(counts[k] for k in columns),flush=True)


if __name__ == "__main__":
    audit()
