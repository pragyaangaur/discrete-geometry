"""Rebuild the tests using square roots and tuple Clifford products."""
from math import comb, prod
from itertools import product, combinations
import virtual as v
import crosscheck as c


def replay(word):
    d = {k:int(x)-1 for k,x in zip(v.triples,word) if 2 not in k and (1 not in k or 0 in k)}
    for k,x in zip(v.triples,word):
        tail = tuple(i for i in k if i>2)
        if tail:
            assert d[tuple(range(3-len(tail)))+tail] == int(x)-1
    w, inner, mul = c.w, c.inner, c.mul
    F = {k: x * prod(w[i] for i in k) for k, x in d.items() if x}
    L = [
        {
            tuple(j for j in k if i != j): (-1) ** k.index(i) * x
            for k, x in F.items()
            if i in k
        }
        for i in v.I
    ]
    N = inner(F, F)
    Q = {k: x / 2 for k, x in mul(F, F).items() if k}
    D = (
        3 * N * N
        - sum(inner(a, b) ** 2 for a, b in product(L, repeat=2))
        + 2 * inner(Q, Q)
    ) / 6
    J = inner(mul(Q, Q, targets=Q), Q) / 3
    for i, j in combinations(range(9), 2):
        b = mul(mul(L[i], L[j - 1], True), F, True)
        J += 29 * (1 if i == j - 1 else 2) * inner(b, b) / 324
    p = w[0]**2
    g = p*w[1]**2
    u = sum(a*a for a in w[3:])
    def e(i):
        return sum(prod(s)**2 for s in combinations(w[3:],i))
    E = e(3)+p*e(2)+g*u
    B = (p+u)*(e(5)+p*e(4)+g*e(3))
    C = (p+u)**2*g*e(5)
    P = D+E*(E-N)-B
    pos = c.ctx.from_dict({k:a for k,a in P.terms() if a>0})
    H = 5832*E*(E*P+C-(E-N)*B-J)-7128*B*pos
    n = int(H.degrees()[1])//2
    rows = [{} for i in range(n+1)]
    for (i,j,*k),a in H.terms():
        assert a==int(a) and i>=j and all(b%2==0 for b in (i,j,*k))
        rows[int(j)//2][(int(i+j)//2,0,*(int(b)//2 for b in k))] = int(a)
    x,t = v.w[:2]
    s = sum(v.w[3:])
    ans = 0
    for j,row in enumerate(rows):
        a = sum(comb(j,k)*x**k*(9*s)**(j-k) for k in range(j+1))
        b = sum(comb(n-j,k)*t**(j+k) for k in range(n-j+1))
        ans += v.ctx.from_dict(row)*a*b*(27*s)**(n-j)
    assert ans == v.certificate(word)


for word in (v.here / "cases.txt").read_text().split():
    first, moved = v.move(word)
    # Invert the permutation on the basis, counting crossings of the block.
    coeff = dict(zip(v.triples, moved))
    for t,digit in zip(v.triples, word):
        j = sum(first<=i<first+3 for i in t)
        k = sum(i<first for i in t)
        key = tuple(sorted(i+3 if i<first else i-first if i<first+3 else i for i in t))
        assert int(digit)-1 == (-1)**(j*k)*(int(coeff[key])-1)
    replay(moved)
    print("confirmed",word,flush=True)
