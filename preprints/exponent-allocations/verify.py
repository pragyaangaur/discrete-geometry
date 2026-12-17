"""Verify the extension using the original polynomial constructor from Paper 132."""
from pathlib import Path
from fractions import Fraction
from collections import Counter,defaultdict
import json,gzip,runpy
if not __debug__:raise RuntimeError('Enable assertions.')
root=Path(__file__).resolve().parent
previous=root.parent/'second-compound-estimate'
base=runpy.run_path(str(previous/'verify.py'))
def check(pair,data):
    poly=base['polynomial'](pair)
    exp=base['exp']
    masses=Counter()
    used=Counter()
    moments=defaultdict(lambda:[0]*7)
    for t,u,a,b in data:
        assert type(a)==type(b)==int and min(a,b)>0
        assert poly[t]<0<poly[u]
        q=Fraction(a,b)
        masses[t]+=q
        used[u]+=q
        for k,(x,y) in enumerate(zip(exp(t),exp(u))):
            moments[t][k]+=q*(y-x)
    assert all(not any(v) for v in moments.values())
    assert all(used[u]<=poly[u] for u in used)
    assert masses==Counter({t:-v for t,v in poly.items() if v<0})
    print(pair,len(masses),'negative monomials,',len(data),'allocations',flush=True)
def run():
    todo=set(map(tuple,json.loads((previous/'classes.json').read_text())))
    assert len(todo)==45
    with gzip.open(root/'cert.json.gz','rt') as f:data=json.load(f)
    for p,rows in data:
        todo.remove(tuple(p))
        check(tuple(p),rows)
    cases=json.loads((root/'obstructions.json').read_text())
    assert len(cases)==len({tuple(p) for p,w,k,c in cases})==15
    for p,w,k,c in cases:
        assert tuple(p) in todo and sorted(w)==[-40,-19,0,0,0,1,1]
        coeff=Counter()
        for t,v in base['polynomial'](tuple(p)).items():
            coeff[sum(i*j for i,j in zip(base['exp'](t),w))]+=v
        assert k==max(j for j in coeff if coeff[j])==-9
        assert coeff[k]==c==-43200
        assert sum(abs(v) for v in coeff.values())<10**11
    print('15 exact obstructions verified.')
    disks=base['disks']
    ids={tuple(sorted(t)):i for i,t in enumerate(disks)}
    rev=[ids[tuple(sorted(tuple(7-x for x in t[::-1]) for t in fs))] for fs in disks]
    expanded=todo|{tuple(sorted((rev[i],rev[j]),reverse=True)) for i,j in todo}
    print(len(data),'certificates,',len(todo),'remaining classes covering',len(expanded),'pairs.')
    assert sorted(todo)==list(map(tuple,json.loads((root/'classes.json').read_text())))
if __name__=='__main__':run()
