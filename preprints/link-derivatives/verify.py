"""Exact integer checks of derivative exclusions for ternary words."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError('Enable assertions.')

indices = range(7)
pairs = list(combinations(indices, 2))
triples = list(combinations(indices, 3))
zero = (0,)*7


def mul(*factors):
    p = {zero: 1}
    for factor in factors:
        r = Counter()
        for a, u in p.items():
            for b, v in factor.items():
                r[tuple(x+y for x,y in zip(a,b))] += u*v
        p = r
    return p


def elementary(d):
    return {tuple(int(i in t) for i in indices): 1 for t in combinations(indices,d)}


def derivative(f, i):
    return {a[:i]+(a[i]-1,)+a[i+1:]: v*a[i] for a,v in f.items() if a[i]}


def add(dest, k, src):
    if k:
        for a,v in src.items():
            dest[a] += k*v


S, H, E, F, J, K, O = map(elementary, range(1,8))
B, C = mul(S,J), mul(S,S,O)
E2 = mul(E,E)
E3 = mul(E,E2)
BE = mul(B,E)


def linear_combination(*terms):
    out = Counter()
    for k, src in terms:
        add(out, k, src)
    return {a:v for a,v in out.items() if v}


@lru_cache(None)
def packet(i, use_pf):
    q = derivative(E,i)
    v = derivative(B,i)
    w = derivative(C,i)
    p = linear_combination((-36,mul(v,E2)), (36,mul(w,E)),
                           (36,mul(q,BE)), (-98,mul(q,C)))
    return mul(H,p) if use_pf else p


@lru_cache(None)
def shift(t, use_pf, index):
    monomial = {tuple(int(i in t) for i in indices): 1}
    if index == 3:
        return mul(monomial, linear_combination((36,E3),(-84,BE),(108,C)))
    p = [linear_combination((36,E3),(-72,BE),(147,C)), BE, C][index]
    return mul(monomial, H, p) if use_pf else mul(monomial,p)


def polynomial(word, mask, use_pf):
    assert type(mask) is int and 0 < mask < 128
    assert len(word) == 35 and set(word) <= set('012')
    coeff = dict(zip(triples, (int(c)-1 for c in word)))
    selected = {i for i in indices if mask & (1 << i)}
    p = Counter()
    for i in selected:
        add(p, 1, packet(i,use_pf))
    for t in pairs:
        s = selected.difference(t)
        q = len(s)
        u = sum(coeff[tuple(sorted((*t,i)))] == 0 for i in s)
        for h,k in enumerate([u, 6*min(0,q-2*u), -13*max(0,3*u-2*q)]):
            if k:
                add(p, k, shift(t,use_pf,h))
    if use_pf:
        for i in selected:
            def link(a,b):
                return coeff[tuple(sorted((i,a,b)))] * (-1)**((a<i)+(b<i))
            for t in combinations(sorted(set(indices)-{i}),4):
                a,b,c,d = t
                pf = link(a,b)*link(c,d)-link(a,c)*link(b,d)+link(a,d)*link(b,c)
                if pf:
                    add(p,pf**2,shift(t,True,3))
    return p


@lru_cache(None)
def transfers(a):
    options = []
    for j in indices:
        for i in range(j):
            if a[i] and a[j]:
                u, v = list(a), list(a)
                u[i] += 1
                u[j] -= 1
                v[i] -= 1
                v[j] += 1
                options.append((tuple(u), tuple(v)))
    return options


def check(p):
    count = 0
    for a in sorted((a for a in p if p[a]<0), key=lambda a:(p[a],a[::-1])):
        while p[a] < 0:
            best = 0
            for u,v in transfers(a):
                k = min(p[u],p[v])
                if k > best:
                    best, left, right = k, u, v
            assert best
            k = min(best, (1-p[a])//2)
            p[left] -= k
            p[right] -= k
            p[a] += 2*k
            count += 1
    assert min(p.values()) >= 0
    return count


def read(path):
    with gzip.open(path, 'rt') as f:
        return json.load(f)


def audit(root, masks):
    words = read(root/'seven-spatial-cuts'/'remaining.json.gz')['ternary']
    source = read(root/'weighted-reattachment'/'remaining.json.gz')
    assert len(source) == 8742 and len(words) == len(masks) == 22129
    active = {i for j,i in source}
    assert len(active) == 5118
    counts = Counter()
    for i, code in enumerate(masks):
        assert type(code) is int and -127 <= code <= 127
        if code:
            assert i in active
            count = check(polynomial(words[i], abs(code), code < 0))
            counts['degree 13' if code < 0 else 'degree 11'] += 1
            counts['squares'] += count
    print(counts)
    result = [[j,i] for j,i in source if not masks[i]]
    print('Remaining pairs', len(result), 'classes', len({i for j,i in result}))
    assert counts == Counter({'degree 11':3172, 'degree 13':2, 'squares':276})
    assert len(result) == 3072 and len({i for j,i in result}) == 1944
    return result


if __name__ == '__main__':
    folder = Path(__file__).resolve().parent
    remaining = audit(folder.parent, read(folder/'masks.json.gz'))
    assert remaining == read(folder/'remaining.json.gz')
    print('Independent replay passed.')
