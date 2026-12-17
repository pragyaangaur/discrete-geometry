from pathlib import Path
from itertools import combinations
from collections import Counter
P=[tuple(map(int,s.split())) for s in Path(__file__).with_name('vertices.txt').read_text().splitlines()]
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    x,y,z=a
    u,v,w=b
    return y*w-z*v,z*u-x*w,x*v-y*u
def det(a,b,c):return dot(a,cross(b,c))
I=range(31)
sides=[[],[]]
for i,j,k in combinations(I,3):
    n=cross(sub(P[j],P[i]),sub(P[k],P[i]))
    values=[dot(n,sub(P[l],P[i])) for l in I if l not in (i,j,k)]
    if min(values)>=0:
        assert min(values)>=336
        sides[0].append((i,j,k))
    elif max(values)<=0:
        assert max(values)<=-385
        sides[1].append((i,j,k))
A=[]
for fs in sides:
    assert len(fs)==29
    cnt=Counter(e for f in fs for e in combinations(f,2))
    assert max(cnt.values())==2
    assert {e for e,c in cnt.items() if c==1}=={(i,i+1) for i in range(30)}|{(0,30)}
    A.append(sum(det(P[i],P[j],P[k]) for i,j,k in fs))
assert A==[-60598400,95312537]
v=[sub(b,a) for a,b in zip(P,P[1:])]
assert len(v)==30 and P[0]==(0,0,0)
assert min(dot(e,P[-1]) for e in v)==3154
D=[dot(e,e) for e in v]
T=30*sum(D)
assert (min(D),max(D),T)==(2441,2550,2245770)
H=sum(det(P[-1],a,b) for a,b in zip(P,P[1:]))
F=[H-2*a for a in A]
W=A[1]-A[0]
assert (H,F,W)==(85098081,[206294881,-105526993],155910937)
assert 27*3141**2*F[0]**2 > 1000**2*T**3
assert 27*22**2*W**2 < 7**2*(30**2*2441)**3
if __name__=='__main__':print('58 strict supports, two disks, positive heights and both strict comparisons passed.')

def graded():
    P=[tuple(map(int,s.split())) for s in Path(__file__).with_name('graded.txt').read_text().splitlines()]
    I=range(len(P))
    A=[]
    assert len(P)==46 and P[0]==(0,0,0)
    for sign in [1,-1]:
     fs=[];mind=[]
     for i,j,k in combinations(I,3):
      n=cross(sub(P[j],P[i]),sub(P[k],P[i]))
      r=min(sign*dot(n,sub(x,P[i])) for l,x in enumerate(P) if l not in (i,j,k))
      if r>=0:fs.append((i,j,k));mind.append(r)
     A.append(sum(det(P[i],P[j],P[k]) for i,j,k in fs))
     assert len(fs)==44 and min(mind)>=6274551
     cnt=Counter(e for f in fs for e in combinations(f,2))
     assert max(cnt.values())==2
     assert {e for e,c in cnt.items() if c==1}=={(i,i+1) for i in range(45)}|{(0,45)}
     if sign==1:
      assert set(fs)=={(0,i,i+1) for i in range(1,15)}|{(15,i,i+1) for i in range(16,30)}|{(i,i+1,45) for i in range(30,44)}|{(0,15,30),(0,30,45)}
    v=[sub(b,a) for a,b in zip(P,P[1:])]
    assert (min(dot(e,P[-1]) for e in v),min(dot(e,p) for e,p in zip(v[1:],P[1:])),min(dot(e,sub(P[-1],p)) for e,p in zip(v[:-1],P[1:])))==(17400520,3985363,3815)
    D=[dot(e,e) for e in v]; T=45*sum(D);assert (min(D),max(D),T)==(3792590,4013874,8088359895)
    H=sum(det(P[-1],a,b) for a,b in zip(P,P[1:]))
    assert A==[-12811009447735,21305184492457] and H==18967034475072
    assert 27*3141**2*(H-2*A[0])**2 > 1000**2*T**3
    assert 27*22**2*(A[1]-A[0])**2 < 7**2*(45**2*min(D))**3
if __name__=='__main__':
    graded()
    print('45 steps, strict support, radial progress and both comparisons passed.')
