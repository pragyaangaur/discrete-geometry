from math import isqrt,prod
from itertools import combinations

def det(x,y,z):
    a,b,c=x
    d,e,f=y
    g,h,i=z
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)
def cross(u,v):
    return u[0]*v[1]-u[1]*v[0]
def gram(B):
    return [[sum(v[i]*v[j] for v in B) for j in range(3)] for i in range(3)]
def heights(C):
    z=(0,0,0)
    return [tuple(a-b for a,b in zip(u,v)) for u,v in zip([z]+C,C+[z])]
def cone(x,y,z):
    a,b,c=cross(x,y),cross(y,z),cross(z,x)
    d=det(x,y,z)
    return abs(d) if min(a,b,c,d)>0 or max(a,b,c,d)<0 else 0
def calc(B,M=10**6):
    n=len(B)
    assert all(len(v)==3 and all(type(t)==int for t in v) for v in B)
    G=gram(B);D=det(*G)
    assert D>0
    L=[det(*[[x-a*b for x,b in zip(row,v)] for row,a in zip(G,v)]) for v in B]
    U=[isqrt((x*M*M-1)//D)+1 for x in L]
    assert min(L)>0 and all(u*u*D>=l*M*M for u,l in zip(U,L))
    C=[tuple(x*u for x in v) for v,u in zip(B,U)]
    H=heights(C)
    S=sum(cone(*t) for t in combinations(H,3))
    p=314159
    d=n-3
    num=S*S*M**(2*d)
    den=D*prod(U)**2
    assert num*d**d*(3*p*100000*n)**2>den*n**(d+1)*(3*(100000*n)**2-p*p)**2
    return S,D,U,num,den

from itertools import product
def expand(v,w):
    p=[0]*(len(v)+len(w)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(w):p[i+j]+=a*b
    return p
def power(v,n):
    a=[1]
    for j in range(n):a=expand(a,v)
    return a
def checklong(B,r):
    q=len(B)
    assert all(len(v)==3 and all(type(t)==int for t in v) for v in B)
    def rot(j):return (2*j*r+q)//(2*q)
    m=[[3+2*(rot(j+1)-rot(j)),2] for j in range(q)]
    n=[sum(w[0] for w in m),2*q]
    G=[[[sum(w[k]*v[i]*v[j] for v,w in zip(B,m)) for j in range(3)] for i in range(3)] for k in range(2)]
    D=[0]*4
    for a,b,c in product(range(2),repeat=3):D[a+b+c]+=det(G[a][0],G[b][1],G[c][2])
    assert min(D)>0
    for v in B:
        t=[0]*3
        for a,b in product(range(2),repeat=2):
            for i in range(3):
                R=[G[a][(i+1)%3],G[b][(i+2)%3]]
                t[a+b]+=v[i]*det(v,*R)
        assert all(5*x<=17*y for x,y in zip(expand(t,n),D))
    S=[0]*4
    items=[(v,[1]) for v in heights(B)]
    for v,(h,k) in zip(B,m):
        items.extend([(v,[h-1,k]),(tuple(-a for a in v),[h-1,k])])
    for (x,a),(y,b),(z,c) in combinations(items,3):
        d=cone(x,y,z)
        if d:
            for i,e in enumerate(expand(expand(a,b),c)):S[i]+=e*d
    gap=[314159**2*x-100900**2*y for x,y in zip(power(S,2),expand(D,power(n,3)))]
    assert min(gap)>0,(q,r,gap)
    return min(gap)

if __name__=='__main__':
    import json
    if not __debug__:raise RuntimeError('Enable assertions')
    with open('short.json') as f:cases=json.load(f)
    assert len(cases)==49
    for n,B in enumerate(cases,11):
        assert len(B)==n
        S,D,U,_,_=calc(B,10000 if n==11 else 10**6)
        print(n,S,D)
    with open('tails.json') as f:tails=json.load(f)
    assert list(map(len,tails))==[19,20]
    for B in tails:
        for r in range(len(B)):
            print(len(B),r,checklong(B,r))
