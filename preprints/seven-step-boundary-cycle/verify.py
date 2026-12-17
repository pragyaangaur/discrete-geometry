"""Independent exact checker. Python 3, no dependencies, assertions required."""
from itertools import combinations
from pathlib import Path
import json
if not __debug__:raise RuntimeError("Run with assertions enabled.")
root=Path(__file__).resolve().parent
triples=list(combinations(range(7),3))
def triangulate(a,b):
    if b==a+1:
        yield []
    for k in range(a+1,b):
        for L in triangulate(a,k):
            for R in triangulate(k,b):
                yield [(a,k,b)]+L+R
disks=list(triangulate(0,7))
assert len(disks)==132
def diagonals(fs):
    return {e for t in fs for e in combinations(t,2) if e[1]-e[0] not in (1,7)}
edges=list(map(diagonals,disks))
assert all(len(e)==5 for e in edges)
assert len(set(map(frozenset,edges)))==132
pairs={(i,j) for i in range(132) for j in range(i) if not edges[i]&edges[j]}
assert len(pairs)==2436

def orient(v):
    return (-1)**sum(x>y for x,y in combinations(v,2))
def quadruple(v):
    a,b,c,d=sorted(v)
    s=orient(v)
    return tuple(s*int(a<=i<b<=j<c<=k<d) for i,j,k in triples)
def face(t):
    a,b,c=t
    # det(P_a,P_b,P_c) = det(P_a,P_b-P_a,P_c-P_b)
    return [int(i<a<=j<b<=k<c) for i,j,k in triples]
def form(fs):
    return tuple(map(sum,zip(*(face(t) for t in fs))))
forms=list(map(form,disks))
def support(i,j):
    fs=disks[i]+[t[::-1] for t in disks[j]]
    rows=[quadruple(t+(v,)) for t in fs for v in range(8) if v not in t]
    links=set()
    for x in range(8):
        adj={}
        for t in fs:
            if x in t:
                k=t.index(x)
                adj[t[(k+1)%3]]=t[(k+2)%3]
        cycle=[min(adj)]
        while len(cycle)<len(adj):cycle.append(adj[cycle[-1]])
        assert len(set(cycle))==len(cycle) and adj[cycle[-1]]==cycle[0]
        for a,b,c in combinations(cycle,3):links.add(quadruple((x,a,b,c)))
    return rows+sorted(links)

def template(code):
    assert len(code)==13 and all(type(x)==int for x in code)
    order=[v//2 for v in code[:7]]
    assert sorted(order)==list(range(7))
    signs={v//2:(-1)**(v%2) for v in code[:7]}
    stream=iter(code[7:])
    def split(V):
        if len(V)==1:return V
        k,m=divmod(next(stream),10)
        assert 0<k<len(V) and 0<=m<=6
        return (set(V[:k]),m,split(V[:k]),split(V[k:]))
    tree=split(order)
    def val(t,node):
        L,m,left,right=node
        n=sum(i in L for i in t)
        if not n:return val(t,right)
        if n==3:return val(t,left)
        i,j,k=t
        return ((1,1),(-1,-1),(0,1),(0,-1),(1,0),(-1,0),(0,0))[m][n-1]*orient([order.index(h) for h in t])*signs[i]*signs[j]*signs[k]
    return tuple(val(t,tree) for t in triples)

def run():
    todo=set(pairs)
    for file,number in [('cert.json',2147),('ext.json',28)]:
        data=json.loads((root/file).read_text())
        assert len(data)==number
        for row in data:
            assert len(row)==(3 if file=='cert.json' else 4)
            i,j,terms=row[:3]
            assert (i,j) in todo and terms
            todo.remove((i,j))
            scale=sum(w for w,c in terms)
            total=[0]*35
            for w,code in terms:
                assert type(w)==int and w>0
                total=[x+w*y for x,y in zip(total,template(code))]
            if len(row)==4:
                A=support(i,j)
                for w,k in row[3]:
                    assert type(w)==type(k)==int and w>0 and 0<=k<len(A)
                    total=[x-w*y for x,y in zip(total,A[k])]
            assert total==[scale*(y-x) for x,y in zip(forms[i],forms[j])],(i,j)
    print('2436 pairs, 2147 unconditional identities, 28 with support,',len(todo),'remaining.')
    return sorted(todo)
if __name__=='__main__':unresolved=run()

def reversal_classes(todo):
    ids={tuple(sorted(t)):i for i,t in enumerate(disks)}
    rev=[ids[tuple(sorted(tuple(7-x for x in t[::-1]) for t in fs))] for fs in disks]
    reps=set()
    for i,j in todo:
        q=tuple(sorted((rev[i],rev[j]),reverse=True))
        assert q in todo
        reps.add(min((i,j),q))
    assert len(reps)==133
    return sorted(reps)

if __name__=='__main__':
    rows=json.loads((root/'classes.json').read_text())
    assert rows==[[i,j] for i,j in reversal_classes(unresolved)]
    print('133 remaining pairs modulo reversal.')
