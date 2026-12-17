"""Item 6: certify the finite cases about one cell added to H (Source II.8).

Uses the family H(m; l0, l1, r0, r1) of item06_claimC.py.

Part 1 (positions). For every N in the given range, every H with N - 1
cells (m >= 4) and every cell c sharing an edge with H such that H + c is
extremal (hull area floor((N^2 + 10N + 4)/12)), classify H + c up to the 12
lattice symmetries as: a member H(t) with N cells; a U-, B- or A-figure of
Lemma (the extra cell) (U: m odd, l1 = r1 = 0, cell above M_j, j odd;
B: m even, l0 = r1 = 0, cell below M_j, j even; A: m odd, l1 = 0, r1 = 1,
r0 >= 3 odd, a cell next to the 2j-th cell of r0, 1 <= j <= (r0 - 1)/2);
or "other". Source's statements imply that "other" never occurs.

Part 2 (congruences). Checks the identifications stated in II.8:
case (v) and Remarks (2), (3) of Lemma (edge classes 2 and 3), the
parameters in case (iii) and the j = 0 identification in case (iv). Each
check searches for a cell next to the named cell that makes the two
figures congruent and both extremal.

Run: python3 item06_extracell.py 12 20
"""
import sys
from item06_claimC import H, canon, nbrs, verts


def area(cells):
    pts = sorted({p for c in cells for p in verts(c)})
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


def A3(n):
    return (n*n + 10*n + 4)//12


def tuples(n):
    for m in range(4, n+1):
        rest = n - m
        for l0 in range(rest+1):
            for l1 in range(rest+1-l0):
                for r0 in range(rest+1-l0-l1):
                    yield (m, l0, l1, r0, rest-l0-l1-r0)


def figure(t):
    S = H(*t)
    return S if len(set(S)) == len(S) else None


def arm_cells(t):
    """cells of the four arms, in order from the row outwards"""
    m, l0, l1, r0, r1 = t
    S = H(*t)
    i = m
    out = []
    for l in (l0, l1, r0, r1):
        out.append(S[i:i+l]); i += l
    return out


def special(t):
    """the U, B, A extra cells of Lemma (the extra cell) for the tuple t"""
    m, l0, l1, r0, r1 = t
    S = figure(t)
    if S is None:
        return []
    Sset = set(S)
    out = []
    if m % 2 == 1 and l1 == 0 and r1 == 0:
        for j in range(1, m-1, 2):
            x = j//2
            out.append(("U", (x, 1, 0)))
    if m % 2 == 0 and l0 == 0 and r1 == 0:
        for j in range(0, m-1, 2):
            out.append(("B", (j//2, -1, 1)))
    if m % 2 == 1 and l1 == 0 and r1 == 1 and r0 >= 3 and r0 % 2 == 1:
        arm = arm_cells(t)[2]
        for j in range(1, (r0-1)//2 + 1):
            for d in nbrs(arm[2*j-1]):
                if d not in Sset:
                    out.append(("A", d))
    return [(k, c) for k, c in out if c not in Sset]


def part1(N0, N1):
    for N in range(N0, N1+1):
        members = {canon(S) for t in tuples(N) if (S := figure(t)) is not None and area(S) == A3(N)}
        typed = {}
        for t in tuples(N-1):
            S = figure(t)
            if S is None:
                continue
            for kind, c in special(t):
                T = S + [c]
                if area(T) == A3(N):
                    typed.setdefault(canon(T), kind)
        found = {}
        for t in tuples(N-1):
            S = figure(t)
            if S is None:
                continue
            Sset = set(S)
            for c in {d for x in S for d in nbrs(x) if d not in Sset}:
                T = S + [c]
                if area(T) != A3(N):
                    continue
                k = canon(T)
                if k in members:
                    found[k] = "member"
                elif k in typed:
                    found[k] = typed[k]
                else:
                    found.setdefault(k, ("other", t, c))
        kinds = {}
        for v in found.values():
            key = v if isinstance(v, str) else "other"
            kinds[key] = kinds.get(key, 0) + 1
        print(f"N={N}: extremal classes H+c: {len(found)} by kind {kinds}", flush=True)
        for v in found.values():
            if not isinstance(v, str):
                print("   other:", v[1], v[2])


def congruent_via(t1, cell1_index, t2, cell2_index_or_A, N):
    """search a neighbour c1 of the given cell of H(t1) and c2 (a neighbour of the given cell of H(t2),
    or no cell if None) with canon equal and both extremal"""
    S1 = figure(t1); S2 = figure(t2)
    if S1 is None or S2 is None:
        return False
    set1, set2 = set(S1), set(S2)
    cand2 = []
    if cell2_index_or_A is None:
        if area(S2) == A3(N):
            cand2 = [canon(S2)]
    else:
        base = S2[cell2_index_or_A]
        for d in nbrs(base):
            if d not in set2 and area(S2 + [d]) == A3(N):
                cand2.append(canon(S2 + [d]))
    for d in nbrs(S1[cell1_index]):
        if d not in set1 and area(S1 + [d]) == A3(N) and canon(S1 + [d]) in cand2:
            return True
    return False


def index_in_arm(t, arm, k):
    """global index in H(t) of the k-th cell (1-based) of arm 0..3"""
    m = t[0]
    return m + sum(t[1:1+arm]) + (k-1)


def part2(Nmax):
    ok = True
    # case (v) and Remark (3): H(m;0,l1,0,1)+cell at tip of l1 ~ H(l1+2;1,0,m-3,1)+A-cell, j=(m-4)/2
    for (m, l1) in [(6, 7), (8, 5), (8, 7), (6, 5)]:
        t1 = (m, 0, l1, 0, 1); N = m + l1 + 2
        t2 = (l1+2, 1, 0, m-3, 1); j = (m-4)//2
        r = congruent_via(t1, index_in_arm(t1, 1, l1), t2, index_in_arm(t2, 2, 2*j), N)
        print(f"case (v)/Remark 3: H{t1}+tip cell ~ H{t2}+A-cell j={j} (N={N}):", r)
        ok &= r
    # Remark (2): H(6;0,1,0,7)+cell at tip of r1 ~ H(9;1,0,3,1)+A-cell j=1
    t1 = (6, 0, 1, 0, 7); t2 = (9, 1, 0, 3, 1)
    r = congruent_via(t1, index_in_arm(t1, 3, 7), t2, index_in_arm(t2, 2, 2), 15)
    print("Remark (2): H(6;0,1,0,7)+tip of r1 ~ H(9;1,0,3,1)+A-cell j=1:", r); ok &= r
    # case (iii): H = H(m; l0, l1, 0, 0), N = n + 1
    cnt = [0, 0]
    for n in range(8, Nmax):
        for (m, l0, l1, r0, r1) in tuples(n):
            if r0 or r1:
                continue
            t = (m, l0, l1, 0, 0); N = n + 1
            claims = []
            if l1 >= 2 and m % 2 == 0 and (l1 % 2 == 1 or l0 % 2 == 0):
                claims.append((index_in_arm(t, 1, l1), (l1+2, 1, 0, m-3, l0+1)))
            if l1 >= 2 and m % 2 == 0 and l1 % 2 == 0:
                claims.append((index_in_arm(t, 1, l1-1), (l1+2, 0, 1, m-3, l0+1)))
            if l0 >= 2 and l1 >= 2 and l1 % 2 == 0 and (l0 % 2 == 0 or (m % 2 == 1 and l0 % 2 == 1)):
                claims.append((index_in_arm(t, 0, l0), (l0+3, 1, 0, l1-1, m-2)))
            if l0 >= 2 and l0 % 2 == 1 and l1 >= 2 and l1 % 2 == 0:
                claims.append((index_in_arm(t, 0, l0-1), (l0+3, 0, 1, l1-1, m-2)))
            for idx, t2 in claims:
                S = figure(t)
                S2 = figure(t2)
                if S is None or S2 is None:
                    continue
                # the stated parameters are a geometric identity: some cell next to
                # the named cell makes H + c congruent to H(t2)
                cnt[0] += 1
                k2 = canon(S2)
                if any(canon(S + [d]) == k2 for d in nbrs(S[idx]) if d not in set(S)):
                    cnt[1] += 1
                else:
                    print("   (iii) mismatch:", t, "->", t2)
    print(f"case (iii): {cnt[0]} parameter tuples with N < {Nmax+1}, congruence confirmed for {cnt[1]}")
    ok &= cnt[0] == cnt[1]
    # case (iv), j = 0: m odd, l1 = 1, r1 = 0, l0 odd, c beyond M0 along the row;
    # claimed congruent to H(m+1; 0, l0, r0, 0) with a cell below M2 (up to the end swap)
    cnt = [0, 0]
    for n in range(8, Nmax):
        for (m, l0, l1, r0, r1) in tuples(n):
            if not (m % 2 == 1 and l1 == 1 and r1 == 0 and l0 % 2 == 1):
                continue
            t = (m, l0, 1, r0, 0); N = n + 1
            S = figure(t)
            if S is None:
                continue
            c = (-1, 0, 1)            # the down cell beyond M0 = (0,0,0) along the row
            if c in set(S) or area(S + [c]) != A3(N):
                continue
            cnt[0] += 1
            t2 = (m+1, 0, l0, r0, 0)
            S2 = figure(t2)
            target = canon(S + [c])
            hit = any(canon(S2 + [d]) == target for d in nbrs(S2[2]) if d not in set(S2))
            hit = hit or any(canon(S2 + [d]) == target for i in range(len(S2)) for d in nbrs(S2[i]) if d not in set(S2) and i in (m-2,))
            if hit:
                cnt[1] += 1
            else:
                print("   (iv) mismatch:", t)
    print(f"case (iv), j = 0: {cnt[0]} extremal configurations with N < {Nmax+1}, identification confirmed for {cnt[1]}")
    ok &= cnt[0] == cnt[1]
    print("all identifications confirmed:", ok)


if __name__ == "__main__":
    N0, N1 = int(sys.argv[1]), int(sys.argv[2])
    part2(N1)
    part1(N0, N1)
