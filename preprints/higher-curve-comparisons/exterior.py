"""Independent check by exterior multiplication, with no pivoting or division."""
from itertools import accumulate
def rows(path):
    with open(path) as f:
        for line in f:yield tuple(map(int,line.split()))
def certify(d,loop=False):
    prefix='loop-' if loop else ''
    steps=list(rows(prefix+'steps%d.txt'%d))
    assert all(len(v)==d and sum(x*x for x in v)<=(10**18 if loop else 10**12) for v in steps)
    n=len(steps)
    p=list(zip(*(accumulate(c,initial=0) for c in zip(*steps))))
    table=[]
    for size in range(1,d):
        layer=[]
        for mask in range(1<<d):
            if mask.bit_count()!=size:continue
            ids=[i for i in range(d) if mask>>i&1]
            layer.append((mask,[(mask^(1<<i),i,(-1)**j) for j,i in enumerate(ids)]))
        table.append(layer)
    seen=set()
    total=0
    for t in rows(prefix+'faces%d.txt'%d):
        assert len(t)==d and min(t)>=1 and max(t)<=n
        label=frozenset(t)
        assert len(label)==d and label not in seen
        seen.add(label)
        base=p[t[0]]
        a=[1]+[0]*((1<<d)-1)
        for layer,k in zip(table,t[1:]):
            v=[x-y for x,y in zip(p[k],base)]
            for m,terms in layer:
                a[m]=sum(sign*a[j]*v[i] for j,i,sign in terms)
        normal=[(-1)**i*a[((1<<d)-1)^(1<<i)] for i in range(d)]
        h=sum(x*y for x,y in zip(normal,base))
        assert h
        total+=abs(h)
        for j,w in enumerate(p):
            delta=h-sum(x*y for x,y in zip(w,normal))
            if j in label:assert delta==0
            else:assert delta*h>0
    print(n,d,len(seen),total,flush=True)
    return total
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    assert certify(8)==10863357692179433648478681170221285364724939273248205524
    assert certify(9)==16617025665021108626861248824796613622921118645437326249215432
    assert certify(10)==30645393791126921403862985890079480458867676359402746181025897216571
    assert certify(10,True)==272416130708380680562747326509303807696433476854847642128445236360839199923525801
