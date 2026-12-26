from collections import Counter

def spaces(k):
    result = {1}
    for _ in range(k):
        bigger = set()
        for mask in result:
            points = [v for v in range(64) if mask >> v & 1]
            for v in range(1,64):
                if not mask >> v & 1:
                    bigger.add(mask | sum(1 << (v ^ p) for p in points))
        result = bigger
    return sorted(mask ^ 1 for mask in result)

def span(basis):
    points = [0]
    for v in basis:
        points += [v ^ x for x in points]
    return sum(1 << v for v in points if v)

lines,planes,fours=map(spaces,(2,3,4))
assert (len(lines),len(planes),len(fours))==(651,1395,651)
meeting={p:sum(1<<i for i,l in enumerate(lines) if p&l) for p in planes}
fourlines={sum(1<<i for i,l in enumerate(lines) if l & p == l) for p in fours}
A=span([1,2,4])
for B in (span([1,8,16]),span([1,2,8])):
    common=A&B
    assert A in meeting and B in meeting
    hist=Counter()
    exceptions=set()
    candidates=[p for p in planes if p&A and p&B]
    def check(mask):
        c=mask.bit_count()
        hist[c]+=1
        if c>31:
            assert c==35 and mask in fourlines
            exceptions.add(mask)
    for C in candidates:
        new=common&C
        if new==common:
            continue
        m=meeting[A]&meeting[B]&meeting[C]
        if not new:
            check(m)
        else:
            for D in candidates:
                if D&C and not D&new:
                    check(m&meeting[D])
    expected = {
        1: {19: 288, 27: 72, 31: 48},
        3: {9: 18432, 15: 55296, 17: 6912, 19: 24000,
            23: 7488, 31: 192, 35: 96},
    }
    assert hist == expected[common.bit_count()]
    print(common.bit_count(),sorted(hist.items()),'exceptional flags',len(exceptions),flush=True)
# All planes outside a fixed 4-space meet at most 19 of its lines.
S=span([1,2,4,8])
sl=[l for l in lines if l&S==l]
h=Counter(sum(bool(l&p) for l in sl) for p in planes if p&S!=p)
print('outside four-space',sorted(h.items()))
assert max(h)==19

# Exact lower-bound arithmetic for the chromatic theorem.
for beta in range(31):
    assert (127-beta)*(63-beta)*(31-beta) > 21*211*(30-beta)
print("All 31 chromatic lower-bound inequalities passed.")
