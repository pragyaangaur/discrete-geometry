from itertools import combinations,combinations_with_replacement
from collections import Counter
V=range(7)
def key(t):return sum(32**i for i in t)
def element(k):return Counter(key(t) for t in combinations(V,k))
def mul(A,B):
 h=Counter()
 for a,v in A.items():
    for b,w in B.items():h[a+b]+=v*w
 return h
def scale(n,h):return Counter({a:n*v for a,v in h.items()})
E=element(3);S=element(1);B=mul(S,element(5));C=mul(mul(S,S),element(7))
K=scale(6,mul(E,E));K.subtract(scale(7,B))
H=scale(6,mul(B,E));H.subtract(scale(6,C))
sets=sorted(key(t) for t in combinations_with_replacement(V,9))
with open('all.txt','w') as f:
 print(len(sets),file=f)
 for t in sets:print(t,H[t],*(K[t-key(u)] for u in combinations(V,3)),file=f)
