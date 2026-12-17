"""Independent expansion in square roots of the seven weights."""
import itertools
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction
import gzip
import json

from rankcheck import Polynomial, contract, half_square, inner, multiply, verify_normal

if not __debug__:
    raise RuntimeError("Enable assertions.")

indices = range(7)
units = [1 << (5*i) for i in indices]


def elementary(n):
    return Polynomial({2*sum(units[i] for i in t): 1 for t in combinations(indices, n)})


E = elementary(3)
B = elementary(1)*elementary(5)
C = elementary(1).square()*elementary(7)


def divide(p, n):
    assert all(x % n == 0 for x in p.values())
    return Polynomial({k: x//n for k, x in p.items() if x})


def polynomial(word, mode):
    assert len(word) == 35 and set(word) <= set("012")
    form = {frozenset(t): Polynomial({sum(units[i] for i in t): int(d)-1})
            for t, d in zip(combinations(indices, 3), word) if d != "1"}
    norm = inner(form, form)
    missing = E-norm
    links = [contract(form, i) for i in indices]
    q = half_square(form)
    tr = sum((inner(x, y).square() for x, y in product(links, repeat=2)), Polynomial())
    defect = divide(3*norm.square()-tr+2*inner(q, q), 6)
    cube = inner(q, multiply(q, q))
    trace = Polynomial()
    matrix = {}
    metric = Polynomial()
    for i in indices:
        for j in range(i+1):
            four = multiply(links[i], links[j], True)
            value = multiply(four, form, True).get(frozenset(indices), Polynomial())
            entry = divide(value, 3)
            matrix[i,j] = matrix[j,i] = sum(entry.values())
            if i == j:
                trace = trace + entry
            metric = metric + (1 if i == j else 2)*divide(value, 3).square()
    p = defect+E*missing-B
    positive = Polynomial({k: x for k, x in p.items() if x > 0})
    z = 24*(E*p+C-missing*B)-8*cube-19*metric
    assert mode in range(1, 7)
    if mode >= 3:
        def minor(rows, cols):
            return sum((-1)**sum(x>y for x,y in combinations(t,2)) *
                matrix[rows[0],t[0]] * matrix[rows[1],t[1]] * matrix[rows[2],t[2]]
                for t in itertools.permutations(cols))
        triples = list(combinations(indices,3))
        assert all(minor(u,v)==0 for u in triples for v in triples)
        assert any(matrix[i,i]*matrix[j,j]<matrix[i,j]**2 for i,j in combinations(indices,2))
        z = z - 5*metric+30*trace.square()
    result = 7*z-24*E*positive if mode in (1,3) else 6*E*z-168*B*positive
    assert all(not (k & sum(units)) for k, v in result.items() if v)
    return result


def unpack(k):
    assert type(k) is int and 0<=k<16**7
    return sum(2*((k>>(4*i))&15)*units[i] for i in indices)

def certify(p,mode,groups):
    if mode in (5,6):
        a,b,c,d,e,f,g=[Polynomial({2*k:1}) for k in units]
        x=2*(c+d+e)*(b*f-c*d-c*e-d*e)+c*d*e if mode==5 else 2*(d+e)*((b+c)*f-d*e)
        p=p-36*a*f*f*g*g*g*x.square()
    for key,scale,terms in groups:
        assert type(scale) is int and scale>0
        k=unpack(key)
        assert p[k]<0
        balance=[0]*7
        for slot,num in terms:
            t=unpack(slot)
            assert type(num) is int and num>0
            q=Fraction(num,scale)
            p[t]-=q
            assert p[t]>=0
            p[k]+=q
            for j in indices:
                balance[j]+=num*((t//units[j])%32-(k//units[j])%32)
        assert not any(balance) and p[k]==0
    assert all(v>=0 for v in p.values())

def last_word():
    """Expand the twelve face determinants in the stated step order."""
    path = [7,6,4,1,0,2,5]
    steps = [3,2,4,5,6,1]
    faces = "647 675 654 451 417 713 725 732 523 530 501 103".split()
    pos = {7: frozenset()}
    for x,y,i in zip(path, path[1:], steps):
        pos[y] = pos[x] | {i}
    pos[3] = pos[0] | {0}
    coeff = {t: 0 for t in combinations(indices, 3)}
    for face in faces:
        for t in product(*(pos[int(x)] for x in face)):
            if len(set(t)) == 3:
                coeff[tuple(sorted(t))] += (-1)**sum(i>j for i,j in combinations(t,2))
    formula = {t: 0 for t in coeff}
    for t in combinations(steps,3):
        formula[tuple(sorted(t))] -= (-1)**sum(i>j for i,j in combinations(t,2))
    for i,j in list(product([3,2,4],[5,6])) + [(5,6),(1,6)]:
        formula[0,i,j] += 1
    assert coeff == formula
    return ''.join(str(x+1) for x in coeff.values())


if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    verify_normal()
    base=folder.parent
    source=json.load(gzip.open(base/'clifford-defect/remaining.json.gz'))
    words=json.load(gzip.open(base/'seven-spatial-cuts/remaining.json.gz'))['ternary']
    cases=json.load(gzip.open(folder/'amgm.json.gz'))
    assert len(source)==259 and len({i for j,i in source})==173
    assert len(cases)==172 and sum(len(row[2]) for row in cases)==2273
    assert [sum(h==m for _,h,_ in cases) for m in range(1,7)]==[99,64,2,4,1,2]
    seen=set()
    for i,mode,groups in cases:
        assert type(i) is int and 0<=i<len(words) and type(mode) is int
        assert i not in seen and i in {h for j,h in source}
        seen.add(i)
        certify(polynomial(words[i],mode),mode,groups)
    remain=[p for p in source if p[1] not in seen]
    assert remain==[[28530,13005]]==json.load(gzip.open(folder/'remaining.json.gz'))
    assert words[13005]==last_word()=="11112112212222220000000002220000000"
    print("Verified 172 exclusions. Only pair 28530 in class 13005 remains.")
