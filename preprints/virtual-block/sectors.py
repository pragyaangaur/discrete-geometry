"""Cover the remaining four-coordinate comparison by 52 substitutions."""
from itertools import permutations
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'axial-trace'))
from axis import raw, test, squares, w, ctx

word = (here / 'sector.txt').read_text().strip()
pairs = ((0,1),(5,6))
outside = w[2]+w[3]+w[4]+w[7]


def central(order, second, part):
    a,b,c,d = order
    v = list(w)
    pieces = [(d,2),(c,1),(a,1)] if second else [(a,2),(d,1),(c,1)]
    i,k = pieces[part]
    v[i] += w[b]
    v[b] = sum(m*v[j] for j,m in pieces[:part])+k*w[b]
    if not second:
        v[d] += v[a]
    v[c] += v[d]
    v[a] += v[c] + (v[d] if second else 0)
    bounded = order[:1+(part==2)] if second else ()
    return v, bounded


def simplex(z, indices):
    if not indices:
        return z
    rows = {}
    for k,c in z.terms():
        j = int(sum(k[i] for i in indices))
        rows.setdefault(j,{})[k] = c
    n = max(rows)
    t = 1+sum(w[i] for i in indices)
    return sum(ctx.from_dict(row)*outside**j*t**(n-j) for j,row in rows.items())


def verify():
    p = test(word,2)
    for left,right in permutations(pairs):
        for a,b in permutations(left):
            u = sum(w)-w[a]-w[b]
            v = list(w)
            v[a] += u
            q = raw(word,a,b,True)[1]
            print('large',a,b,squares(q.compose(*v)*u**3),flush=True)
            for c,d in permutations(right):
                counts = []
                for second in (False,True):
                    for part in range(3):
                        v,indices = central((a,b,c,d),second,part)
                        counts.append(squares(simplex(p.compose(*v),indices)))
                print('central',a,b,c,d,counts,flush=True)


if __name__ == '__main__':
    verify()
