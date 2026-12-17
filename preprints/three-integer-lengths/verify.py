"""Integer coefficient verification for determinants through degree three."""
from itertools import permutations
C=[[1,-1,-1],[1,1,-1],[1,-1,1]]
V=[[-2,4,3],[-3,-3,3],[-4,2,-3]]
zero=(0,0,0,0)
def add(x,y):return tuple(i+j for i,j in zip(x,y))
def neg(x):return tuple(-i for i in x)
def mul(x,y):return tuple(sum(x[j]*y[k-j] for j in range(k+1)) for k in range(4))
def det(a):
    z=zero
    for p in permutations(range(4)):
        v=(1,0,0,0)
        for i,j in enumerate(p):v=mul(v,a[i][j])
        z=add(z,neg(v) if sum(i>j for k,i in enumerate(p) for j in p[k+1:])%2 else v)
    return z

def rows():
    s=[[(0,6*x,6*y,-2*x if i!=1 else 0) for x,y in zip(C[i],V[i])]+[zero] for i in range(3)]
    b=[[(6,0,0,0) if i==j else (0,3,0,0) for j in range(3)]+[zero] for i in range(3)]
    points=[[zero]*4]
    for v in [s[0],b[0],s[1],b[1],[zero]*3+[(6,0,0,0)],s[2],b[2]]:
        points.append([add(x,y) for x,y in zip(points[-1],v)])
    return points

codes='1236 1267 1345 1356 2347 2367 3456 3467 4567'.split()
def check():
    p=rows()
    total=zero
    for code in codes:
        ids=list(map(int,code))
        line=[]
        for i in range(8):
            if i in ids:continue
            k=det([[add(x,neg(y)) for x,y in zip(p[j],p[ids[0]])] for j in ids[1:]+[i]])
            z=next(j for j,v in enumerate(k) if v)
            assert k[z]%1296==0
            line.append((z,k[z]//1296))
            if i==0:total=add(total,k if k[z]>0 else neg(k))
        assert all(v*line[0][1]>0 for _,v in line)
        print(code,line)
    print(total)
    assert total==(1296,11664,-16524,-91368)
if __name__=='__main__':check()
