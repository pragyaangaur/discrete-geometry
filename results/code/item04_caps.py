"""Item 4: polycubes "box plus small caps" and the values m they realise.

A polycube here is the box G x [0, H-1] with G = {0..A} x {0..B} (all lattice
points), plus a top cap of at most two layers (z = H, H+1) and a bottom cap
of at most two layers (z = -1, -2). Each cap layer is a set of points of G,
and a second cap layer lies above (below) points of the first, so the
polycube is connected. For every such polycube the script computes
m = 6 vol(conv P) - 6n exactly (6 vol of the lattice polytope conv C via an
exact facet enumeration in integers, then Lemma B), and checks that m does
not change when H grows by one. Such a polycube with height H has
n = N H + p cells (N = (A+1)(B+1), p = number of cap cells), so each record
(N, p, m) shows that m occurs for every n = p (mod N) with n >= p + N H0.

Usage: python3 item04_caps.py MMAX [ABMAX] [CAPMAX]
Prints, for every m <= MMAX, the residue classes covered, and for each
m in a target list the smallest modulus check: whether all n >= n0 are
covered and the uncovered n below a bound.
"""
import itertools
import sys
from fractions import Fraction
from math import gcd


def hull6_3d(pts):
    """6 * volume of conv(pts), pts integer triples, exact."""
    pts = list(set(pts))
    k = len(pts)
    planes = set()
    total = 0
    if k < 4:
        return 0
    for i, j, l in itertools.combinations(range(k), 3):
        a = [pts[j][t]-pts[i][t] for t in range(3)]
        b = [pts[l][t]-pts[i][t] for t in range(3)]
        n = (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
        if n == (0, 0, 0):
            continue
        d0 = sum(n[t]*pts[i][t] for t in range(3))
        pos = neg = False
        for q in pts:
            s = sum(n[t]*q[t] for t in range(3)) - d0
            if s > 0:
                pos = True
            elif s < 0:
                neg = True
            if pos and neg:
                break
        if pos and neg:
            continue
        if pos:
            n = tuple(-x for x in n); d0 = -d0
        g = gcd(gcd(abs(n[0]), abs(n[1])), abs(n[2]))
        n = tuple(x//g for x in n); d0 //= g
        if (n, d0) in planes:
            continue
        planes.add((n, d0))
        c = 2 if n[2] else (1 if n[1] else 0)
        face = [q for q in pts if sum(n[t]*q[t] for t in range(3)) == d0]
        proj = [tuple(q[t] for t in range(3) if t != c) for q in face]
        a2 = hull2(proj)
        h = d0 - sum(n[t]*pts[0][t] for t in range(3))
        num = a2 * h
        assert num % abs(n[c]) == 0
        total += num // abs(n[c])
    return total


def hull2(pts):
    pts = sorted(set(pts))
    if len(pts) < 3:
        return 0
    def cr(o, a, b):
        return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cr(up[-2], up[-1], p) <= 0:
            up.pop()
        up.append(p)
    h = lo[:-1] + up[:-1]
    return abs(sum(h[i][0]*h[(i+1) % len(h)][1] - h[(i+1) % len(h)][0]*h[i][1] for i in range(len(h))))


def mvalue(C):
    """m = 6 vol(conv(C + [0,1]^3)) - 6 |C| via Lemma B."""
    C = list(C)
    v6 = hull6_3d(C)
    axy = hull2([(p[0], p[1]) for p in C]); axz = hull2([(p[0], p[2]) for p in C]); ayz = hull2([(p[1], p[2]) for p in C])
    w = sum(max(p[t] for p in C) - min(p[t] for p in C) for t in range(3))
    return v6 + 3*(axy + axz + ayz) + 6*w + 6 - 6*len(C)


def caps(G, maxcells):
    """cap descriptions: (layer1, layer2) with layer2 subset of layer1, sizes summing to <= maxcells"""
    out = [((), ())]
    for s1 in range(1, maxcells+1):
        for L1 in itertools.combinations(G, s1):
            out.append((L1, ()))
            for s2 in range(1, min(s1, maxcells - s1)+1):
                for L2 in itertools.combinations(L1, s2):
                    out.append((L1, L2))
    return out


def build(A, B, H, top, bot):
    C = [(x, y, z) for x in range(A+1) for y in range(B+1) for z in range(H)]
    C += [(x, y, H) for (x, y) in top[0]] + [(x, y, H+1) for (x, y) in top[1]]
    C += [(x, y, -1) for (x, y) in bot[0]] + [(x, y, -2) for (x, y) in bot[1]]
    return C


def records(ABMAX, CAPMAX, MMAX):
    rec = {}
    for A in range(1, ABMAX+1):
        for B in range(A, ABMAX+1):
            G = [(x, y) for x in range(A+1) for y in range(B+1)]
            N = len(G)
            cl = caps(G, CAPMAX)
            # value of one cap measured on a box with the other side empty
            single = {}
            for c in cl:
                m3 = mvalue(build(A, B, 3, c, ((), ())))
                single[c] = m3
            for i, top in enumerate(cl):
                if single[top] > MMAX:
                    continue
                for bot in cl[i:]:
                    if single[top] + single[bot] > MMAX + 20:   # loose filter, exact value below
                        continue
                    p = len(top[0]) + len(top[1]) + len(bot[0]) + len(bot[1])
                    m3 = mvalue(build(A, B, 3, top, bot))
                    if m3 > MMAX:
                        continue
                    m4 = mvalue(build(A, B, 4, top, bot))
                    assert m3 == m4, (A, B, top, bot)
                    key = (m3, N, p % N)
                    nmin = 3*N + p   # verified heights H = 3, 4; the value is the same for all H >= 3
                    if key not in rec or rec[key][0] > nmin:
                        rec[key] = (nmin, A, B, top, bot)
    return rec


if __name__ == "__main__":
    MMAX = int(sys.argv[1]); ABMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    CAPMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    rec = records(ABMAX, CAPMAX, MMAX)
    L = 1
    for (_, N, _) in rec:
        L = L * N // gcd(L, N)
    for m in range(MMAX+1):
        cov = [k for k in rec if k[0] == m]
        if not cov:
            print(f"m={m}: no record"); continue
        res = set()
        for (_, N, r) in cov:
            res |= {x for x in range(L) if x % N == r}
        full = len(res) == L
        nb = 0
        if full:
            # smallest n0 such that all n >= n0 are covered by a record with nmin <= n
            n = 300
            while n > 0:
                ok = any((n - r) % N == 0 and rec[(m, N, r)][0] <= n for (_, N, r) in cov)
                if not ok:
                    break
                n -= 1
            nb = n + 1
        print(f"m={m}: residues mod {L} covered {len(res)}/{L}" + (f", all n >= {nb} realised" if full else ""))
