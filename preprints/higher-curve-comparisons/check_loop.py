"""Integer lower certificates. No dependencies beyond Python 3."""
from itertools import accumulate
from math import isqrt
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
    u=read('loop-steps%d.txt'%d)
    n=len(u)
    assert n==44 and all(len(v)==d and any(v) for v in u)
    assert all(sum(col)==0 for col in zip(*u))
    L=sum(isqrt(sum(x*x for x in v)-1)+1 for v in u)
    assert L==1000000025
    p=list(zip(*(accumulate(c,initial=0) for c in zip(*u))))
    total=count=0
    prev=()
    for t in read('loop-faces%d.txt'%d):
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
    assert total*120*(10*314159)**5*10000>10003*L**10*100000**5
    print('lower ratio in millionths',total*120*(10*314159)**5*10**6//(L**10*100000**5))
    def dot(v,w):return sum(x*y for x,y in zip(v,w))
    for i in range(n):
        for j in range(i+1,n):
            v,w=u[i],u[j]
            a,b,c=dot(v,v),dot(v,w),dot(w,w)
            assert a*c>b*b
            if j==i+1 or (i==0 and j==n-1):continue
            z=[x-y for x,y in zip(p[i],p[j])]
            t,r,h=dot(z,v),dot(z,w),dot(z,z)
            assert (a*c-b*b)*h-c*t*t-a*r*r+2*b*t*r>0

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check(10)
