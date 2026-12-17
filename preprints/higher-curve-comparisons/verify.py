"""Integer lower certificates. No dependencies beyond Python 3."""
from itertools import accumulate
from math import factorial
def plane(rows):
    # Solve rows * normal = h * ones by fraction-free elimination.
    n=len(rows)
    a=[list(row)+[1] for row in rows]
    h=1
    for i in range(n):
        if not a[i][i]:
            j=next(j for j in range(i+1,n) if a[j][i])
            a[i],a[j]=a[j],a[i]
        row=a[i];pivot=row[i]
        for j in range(i+1,n):
            b=a[j];c=b[i]
            for t in range(i+1,n+1):
                b[t]=(pivot*b[t]-c*row[t])//h
        h=pivot
    h=abs(h)
    w=[0]*n
    for i in range(n-1,-1,-1):
        w[i]=(a[i][n]*h-sum(a[i][j]*w[j] for j in range(i+1,n)))//a[i][i]
    return h,w
def read(name):
    with open(name) as f:return [tuple(map(int,t.split())) for t in f]
def check(d):
    u=read('steps%d.txt'%d)
    n=len(u)
    assert all(len(v)==d and 0<sum(x*x for x in v)<=10**12 for v in u)
    p=list(zip(*(accumulate(c,initial=0) for c in zip(*u))))
    total=count=0
    prev=()
    for t in read('faces%d.txt'%d):
        assert len(t)==d and tuple(sorted(set(t)))==t and 1<=t[0]<=t[-1]<=n and prev<t
        prev=t
        h,w=plane([p[i] for i in t])
        assert h>0
        for i,v in enumerate(p):
            r=sum(a*b for a,b in zip(w,v))
            assert r==h if i in t else r<h,(t,i,r,h)
        total+=h
        count+=1
    print(d,n,count,total,flush=True)
    num,den=(16,105) if d==8 else (1,24) if d==9 else (32,945)
    m=d//2
    lhs=(total*den*314159**m)**2*d**d
    rhs=(num*100000**m*(10**6*n)**d)**2
    print('squared ratio in millionths, rounded down',10**6*lhs//rhs,flush=True)
    assert lhs>rhs

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check(8)
    check(9)
    check(10)
