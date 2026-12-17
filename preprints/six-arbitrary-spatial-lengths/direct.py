"""Second route through all boundary lists. Run alongside Paper 059 verify.py."""
from pathlib import Path
import importlib.util
import json
from collections import Counter
from verify import polynomials,check
from enumerator import arrays
from orbit import canonical,key,signs,mapping,permutations
if not __debug__:
    raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
source=root.parent/'six-segment-cuts'/'verify.py'
spec=importlib.util.spec_from_file_location('cut_verifier',source)
cut=importlib.util.module_from_spec(spec)
spec.loader.exec_module(cut)

def run():
    B=sorted(arrays())
    assert B==sorted(cut.cases())
    assert len(B)==40097
    print('Full match of independent boundary and coefficient lists')
    targets={canonical(c) for p,F,c in B if max(map(abs,c))<2}
    required={m for m,x in targets}
    assert len(targets)==31750
    maps=[mapping(p) for p in permutations(range(6))]
    C=json.loads((root/'classes.json').read_text())
    assert len(C)==1382
    for c in C:
        assert canonical(c) in targets
        for r in maps:
            m,b=key([c[i]*s for i,s in r])
            if m in required:targets.discard((m,min(b^x for x in signs(m))))
    assert not targets
    print('Verified coverage by direct sign enumeration and permutations')
    extra={i:(mode,z) for i,mode,z in json.loads((root/'direct.json').read_text())}
    stats=Counter()
    for i,c in enumerate(C):
        assert len(c)==20 and set(c)<=set((-1,0,1))
        if i in extra:
            check(c,extra[i])
            stats['squares']+=1
        else:
            for m in (0,1):
                if min(polynomials(c,m).values())>=0:
                    stats[m]+=1
                    break
            else:raise AssertionError(i)
    assert stats=={0:1362,1:17,'squares':3}
    print('All 1382 classes verified directly:',dict(stats))

if __name__=='__main__':run()
