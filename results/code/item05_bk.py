"""Item 5: the numbers b_k and the set Z of Source's Proposition G3 for all
extremal polyiamonds in the output of `iamonds N dump`.

For each extremal figure (one per class under the 12 lattice symmetries) it
checks that the cell graph is a tree, computes a_k (edges of class k: sides
parallel to u1, u2, u2 - u1), the widths w_k of phi = y, x, x + y over the
vertices, b_k = a_k + 1 - w_k, and the set Z: the third class of every
pendant domino and of every pair of leaves of different colours and
different classes. It also computes d_U, d_D (Source: d_U = n_D + 1 - A_U)
and checks Lemma II(b), (d). It prints per n the number of classes, how many have two
vanishing b_k (Conjecture A), and how many have |Z| <= 1 (the residual case
of item 5), with those figures listed.

Run: ./iamonds 20 dump > ext20.txt ; python3 item05_bk.py ext20.txt
"""
import sys
from collections import Counter, defaultdict
from item06_claimC import canon, nbrs, verts


def edge_class(c, d):
    if c[2] == 1:
        c, d = d, c
    x, y, _ = c
    if d == (x, y-1, 1):
        return 1
    if d == (x-1, y, 1):
        return 2
    return 3


def analyse(S):
    Sset = set(S)
    adj = {c: [d for d in nbrs(c) if d in Sset] for c in S}
    E = sum(len(v) for v in adj.values())//2
    tree = E == len(S) - 1
    a = [0, 0, 0]
    for c in S:
        for d in adj[c]:
            if c < d:
                a[edge_class(c, d)-1] += 1
    V = {p for c in S for p in verts(c)}
    phis = [lambda p: p[1], lambda p: p[0], lambda p: p[0]+p[1]]
    w = [max(f(p) for p in V) - min(f(p) for p in V) for f in phis]
    b = [a[k] + 1 - w[k] for k in range(3)]
    Z = set()
    leaves = [c for c in S if len(adj[c]) == 1]
    for p in leaves:
        x = adj[p][0]
        if len(adj[x]) == 2:
            ks = {edge_class(x, y) for y in adj[x]}
            Z |= {1, 2, 3} - ks
    for i, p in enumerate(leaves):
        for q in leaves[i+1:]:
            kp, kq = edge_class(p, adj[p][0]), edge_class(q, adj[q][0])
            if p[2] != q[2] and kp != kq:
                Z |= {1, 2, 3} - {kp, kq}
    nU = sum(1 for c in S if c[2] == 0); nD = len(S) - nU
    AU = max(p[0]+p[1] for p in V) + max(-p[0] for p in V) + max(-p[1] for p in V)
    AD = max(-p[0]-p[1] for p in V) + max(p[0] for p in V) + max(p[1] for p in V)
    d = (nD + 1 - AU, nU + 1 - AD)
    assert d[0] + d[1] == sum(b) and min(d) >= 0 and min(b) >= 0   # Lemma II(b), (d)
    types = Counter((("U", "D")[p[2]], edge_class(p, adj[p][0])) for p in leaves)
    return tree, b, Z, (d, dict(types))


def main(path):
    ext = defaultdict(dict)
    for line in open(path):
        if line.startswith("E "):
            parts = line.split(); n = int(parts[1])
            cells = [tuple(int(t) for t in p.split(",")) for p in parts[2:]]
            ext[n].setdefault(canon(cells), cells)
    print("n classes trees two_zero_b |Z|<=1")
    for n in sorted(ext):
        rows = [analyse(S) for S in ext[n].values()]
        two = sum(1 for t, b, Z, _ in rows if sum(1 for x in b if x == 0) >= 2)
        small = [(b, sorted(Z), info) for t, b, Z, info in rows if len(Z) <= 1]
        print(n, len(rows), sum(1 for r in rows if r[0]), two, len(small))
        if n >= 13:
            for b, Z, (dd, types) in small:
                print("   b =", b, " Z =", Z, " (d_U, d_D) =", dd, " leaf types:", types)


if __name__ == "__main__":
    main(sys.argv[1])
