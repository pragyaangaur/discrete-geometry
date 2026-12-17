"""Exact sign-independent Pfaffian bounds on the output of Paper 058."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from fractions import Fraction
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")
here=Path(__file__).resolve().parent
E=tuple(range(6))
T=list(combinations(E,3))
zero=(0,)*6
ones=(1,)*6

def plus(a,b):
    return tuple(i+j for i,j in zip(a,b))

def mon(S):
    return tuple(int(i in S) for i in E)

def product(p,q):
    r=defaultdict(int)
    for a,x in p.items():
        for b,y in q.items():
            r[plus(a,b)]+=x*y
    return r

def lin(*args):
    out=defaultdict(int)
    for x,p in args:
        for a,v in p.items():out[a]+=x*v
    return out

def sign(L):
    return (-1)**sum(i>j for i,j in combinations(L,2))

def hitchin(c):
    # (interior_i F) wedge F = sum_j K[i,j] interior_j volume
    K=[[0]*6 for _ in E]
    for I,x in zip(T,c):
        for i in I:
            pair=tuple(k for k in I if k!=i)
            for J,y in zip(T,c):
                if set(pair).isdisjoint(J):
                    j,=set(E)-set(pair+J)
                    K[i][j]+=x*y*(-1)**I.index(i)*sign((j,)+pair+J)
    return K

def pfaff(K):
    # Expand all 15 perfect matchings and all 8 endpoint selections.
    out=defaultdict(int)
    for r in permutations(E):
        a,b,d=r[0::2]
        if not a<b<d or not all(i<j for i,j in zip(r[::2],r[1::2])):continue
        p={zero:sign(r)}
        for i,j in zip(r[::2],r[1::2]):
            p=product(p,{mon([i]):K[i][j],mon([j]):-K[j][i]})
        for k,x in p.items():out[k]+=x
    return {plus(k,ones):abs(v) for k,v in out.items() if v}

e=Counter(mon(t) for t in T)
B=product(Counter(mon(t) for t in combinations(E,1)),Counter(mon(t) for t in combinations(E,5)))
def polynomials(c,m):
    K=hitchin(c)
    square=[[sum(K[i][k]*K[k][j] for k in E) for j in E] for i in E]
    lam=square[0][0]
    assert all(square[i][j]==lam*(i==j) for i in E for j in E)
    norm=defaultdict(int)
    for i in E:
        for j in E:
            norm[tuple(1+int(k==i)-int(k==j) for k in E)]+=K[i][j]**2
    M=Counter(mon(t) for t,v in zip(T,c) if not v)
    # R4 = ||K||^2 - 2 lambda + 4 E M - 4 B.
    R4=lin((1,norm),(-2*lam,{ones:1}),(4,product(e,M)),(-4,B))
    cost=lin((4,product(M,B)),(1,pfaff(K)))
    if m==0:return lin((9,product(e,R4)),(-10,cost))
    assert m==1
    return lin((1,product(lin((9,product(e,e)),(-10,B)),R4)),(-9,product(e,cost)))

def check(c,cert):
    mode,rows=cert
    P=polynomials(c,mode)
    for a,b,r,s in rows:
        assert all(type(k)==int and k>=0 for k in a+b) and len(a)==len(b)==6
        assert all(x%2==0 for x in plus(a,b)) and r>0 and s>0
        mid=tuple(x//2 for x in plus(a,b))
        t=Fraction(r,s)
        P[tuple(a)]-=t
        P[tuple(b)]-=t
        P[mid]+=2*t
    assert min(P.values())>=0

def run():
    path=here.parent/'six-segment-cuts'/'classes.json'
    C=json.loads(path.read_text())
    S=json.loads((here/'squares.json').read_text())
    assert len(C)==len(S)==118
    for i,(c,cert) in enumerate(zip(C,S)):
        assert len(c)==20 and set(c)<=set((-1,0,1))
        check(c,cert)
    print(len(C),'forms,',sum(bool(z) for m,z in S),'using squares,',
          sum(len(z) for m,z in S),'squares, sharper estimate on',
          [i for i,(m,z) in enumerate(S) if m])
if __name__=='__main__':run()
