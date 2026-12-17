from enumerator import *
def key(c):
    return sum(1<<j for j,v in enumerate(c) if v),sum(1<<j for j,v in enumerate(c) if v<0)
changes=[sum(1<<j for j,t in enumerate(I) if sum(b[i] for i in t)%2) for b in product((0,1),repeat=6)]
@lru_cache(None)
def signs(mask):
    return {x&mask for x in changes}
def canonical(c):
    m,x=key(c)
    return m,min(x^i for i in signs(m))
def mapping(p):
    V=[tuple(p[i] for i in t) for t in I]
    return [(I.index(tuple(sorted(t))),-1 if sum(a>b for a,b in combinations(t,2))%2 else 1) for t in V]
