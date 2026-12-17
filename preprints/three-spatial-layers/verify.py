"""Exact cone and separation certificates. Run with python3 verify.py."""
import json
from itertools import product

def det(x,y,z):
    a,b,c=x
    d,e,f=y
    g,h,i=z
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)

def minus(p,q):
    return tuple(tuple(a-b for a,b in zip(x,y)) for x,y in zip(p,q))

def cubic(a,b,c):
    d=[0]*4
    for i,j,k in product(range(2),repeat=3):
        d[i+j+k]+=det(a[i],b[j],c[k])
    return d

def check(n,r,rows,lists):
    full=n==24
    assert len(rows)==n and len(lists)==3
    layers=[]
    pos=0
    for i in range(3):
        t=(n+i)//3
        extra=(r+i)//3
        def prefix(j):
            return (2*j*extra+t)//(2*t)
        layer=[((0,0,0),(0,0,0))]
        for j in range(t):
            v=rows[pos]
            assert len(v)==3 and all(type(x)==int for x in v)
            assert 0<sum(x*x for x in v)<=10**12
            w=1+prefix(j+1)-prefix(j)
            p,q=layer[-1]
            layer.append((tuple(x+w*y for x,y in zip(p,v)),
                          tuple(x+int(full)*y for x,y in zip(q,v))))
            pos+=1
        layers.append(layer)
    total=[0]*4
    for start,facets in enumerate(lists):
        points=[p for layer in layers[start:] for p in layer]
        labels=[i for i,layer in enumerate(layers[start:]) for p in layer]
        assert len(set(map(tuple,facets)))==len(facets)
        for face in facets:
            assert sorted(set(face))==face and len(face)==5-start
            assert all(type(j)==int and 0<j<len(points) for j in face)
            anchor={}
            edges=[]
            for j in face:
                i=labels[j]
                if i in anchor:
                    edges.append(minus(points[j],anchor[i]))
                else:
                    anchor[i]=points[j]
            assert len(edges)==2 and len(anchor)==3-start
            for j,p in enumerate(points):
                if j in face:continue
                v=cubic(*edges,minus(p,anchor[labels[j]]))
                if j==0:
                    sign=1 if v[0]>0 else -1
                    total=[a+sign*b for a,b in zip(total,v)]
                assert sign*v[0]>0 and all(sign*b>=0 for b in v),(n,r,start,face,j,v)
    s=n+r
    b=24 if full else 0
    gap=[a-10**13*(6141*y-20000*z) for a,y,z in zip(total,
            [s**3,3*b*s*s,3*b*b*s,b**3],[s,b,0,0])]
    if n==6: gap[0]=total[0]-5570*10**13*s**3
    assert min(gap if full else gap[:1])>0,(n,r,gap)
    return gap

if __name__=='__main__':
    with open('certificates.json') as f:
        data=json.load(f)
    assert len(data)==19
    for n,(rows,lists) in enumerate(data,6):
        for r in range(24 if n==24 else 1):
            print(n,r,list(map(len,lists)),check(n,r,rows,lists))
