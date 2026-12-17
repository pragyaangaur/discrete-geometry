"""Regenerate all cases and compare both remaining lists, using exact arithmetic."""
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
import gzip, json, os, subprocess, sys, tempfile
from types7 import trees

root = Path(__file__).resolve().parent

@lru_cache(None)
def aut(p):
    d = [p.count(i) + int(i>0) for i in range(8)]
    edges = {tuple(sorted((i,j))) for i,j in enumerate(p,1)}
    return [a for a in permutations(range(8))
            if all(d[i]==d[a[i]] for i in range(8)) and
            all(tuple(sorted((a[i],a[j]))) in edges for i,j in edges)]

def orbits(lines):
    seen = set()
    parents = trees()
    assert len(parents)==23
    for line in lines:
        z,n,*v = map(int,line.split())
        assert len(v)==3*n
        F = [v[i:i+3] for i in range(0,len(v),3)]
        edges = {tuple(sorted(e)) for f in F for e in combinations(f,2)}
        if (z,tuple(sorted(edges))) in seen:
            continue
        for a in aut(parents[z]):
            seen.add((z,tuple(sorted(tuple(sorted((a[i],a[j]))) for i,j in edges))))
        yield [z,list(parents[z]),F]

def run():
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        def call(*cmd):
            return subprocess.run(cmd,cwd=path,check=True,stdout=subprocess.PIPE,text=True).stdout
        for f in ('types7','tables'):
            print(call(sys.executable,root/(f+'.py')),end='')
        for f in ('enum','canon','check'):
            call(os.environ.get('CXX','c++'),'-O3','-std=c++17',root/(f+'.cpp'),'-o',path/f)
            result = call(path/f)
            print(result.splitlines()[0],flush=True)
            if f=='enum':
                assert result.splitlines()[0]=='275226 spheres, 2151249 cases, 1831189 distinct by signs'
        rows = (path/'classes.txt').read_text().splitlines()
        cert = (path/'squares.txt').read_text().splitlines()
        bad = (path/'bad.txt').read_text().splitlines()
        assert len(rows)==len(cert)==108759 and len(bad)==25584
        rest = []
        plain = squares = terms = 0
        for word,line in zip(rows,cert):
            i,n,*data = map(int,line.split())
            assert -1<=i<=7 and len(data)==3*n
            if i==-1:
                rest.append(word)
            plain += i==7
            squares += n>0
            terms += n
        assert (plain,squares,terms)==(59126,2260,4568)
        pairs = list(orbits(bad))
        assert (len(rest),len(pairs))==(22129,10272)
        return dict(ternary=sorted(rest),doubled=pairs)

if __name__=='__main__':
    data = run()
    with gzip.open(root/'remaining.json.gz','rt') as f:
        assert json.load(f)==data
    print('Verified both residual lists.')
