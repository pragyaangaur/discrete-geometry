"""Item 6: check Source's Claim C and the extremal counts for small n.

Input: the output of `iamonds N dump` (lines "E n x,y,s ..." listing every
fixed extremal polyiamond). The script
  1. reduces the extremal figures to classes under the 12 lattice symmetries
     and prints their number for each n;
  2. builds Source's family H(m; l0, l1, r0, r1) (II.8, "An explicit family",
     with the row M_j = (floor(j/2), 0, j mod 2) and arms leaving across the
     edge parallel to the row and leaning outwards) for all m >= 4, and the
     family "H with n - 1 cells plus one edge-adjacent cell";
  3. reports, for each n, how many extremal classes are congruent to some
     H(t) with n cells, how many only to some H(t) plus one cell, and how
     many to neither (Claim C says: none, for n >= 6).

Run: ./iamonds 16 dump > ext.txt ; python3 item06_claimC.py ext.txt
"""
import sys
from collections import defaultdict


def verts(c):
    x, y, s = c
    if s == 0:
        return ((x, y), (x+1, y), (x, y+1))
    return ((x+1, y), (x+1, y+1), (x, y+1))


ROT = lambda p: (-p[1], p[0]+p[1])
REF = lambda p: (p[1], p[0])


def canon(cells):
    tris = [verts(c) for c in cells]
    best = None
    for r in range(6):
        for f in (False, True):
            T = []
            for t in tris:
                q = []
                for p in t:
                    for _ in range(r):
                        p = ROT(p)
                    if f:
                        p = REF(p)
                    q.append(p)
                T.append(q)
            mx = min(p[0] for t in T for p in t)
            my = min(p[1] for t in T for p in t)
            key = tuple(sorted(tuple(sorted((p[0]-mx, p[1]-my) for p in t)) for t in T))
            if best is None or key < best:
                best = key
    return best


def nbrs(c):
    x, y, s = c
    if s == 0:
        return [(x, y-1, 1), (x-1, y, 1), (x, y, 1)]
    return [(x, y, 0), (x+1, y, 0), (x, y+1, 0)]


def strip_xband_down(start, l):      # start is a down cell
    out, c = [], start
    while len(out) < l:
        out.append(c)
        x, y, s = c
        c = (x, y, 0) if s == 1 else (x, y-1, 1)
    return out


def strip_xband_up(start, l):        # start is an up cell
    out, c = [], start
    while len(out) < l:
        out.append(c)
        x, y, s = c
        c = (x, y, 1) if s == 0 else (x, y+1, 0)
    return out


def strip_sband_up(start, l):        # band x + y const, going up-left; start up
    out, c = [], start
    while len(out) < l:
        out.append(c)
        x, y, s = c
        c = (x-1, y, 1) if s == 0 else (x, y+1, 0)
    return out


def strip_sband_down(start, l):      # band x + y const, going down-right; start down
    out, c = [], start
    while len(out) < l:
        out.append(c)
        x, y, s = c
        c = (x+1, y, 0) if s == 1 else (x, y-1, 1)
    return out


def H(m, l0, l1, r0, r1):
    row = [(j//2, 0, j % 2) for j in range(m)]
    cells = list(row)
    # left end: M0 is up (arm below, leaning left), M1 is down (arm above, leaning left)
    cells += strip_xband_down((0, -1, 1), l0)
    cells += strip_sband_up((0, 1, 0), l1)
    # right end: each cell gets an arm on its own side, leaning right
    for j, l in ((m-1, r0), (m-2, r1)):
        x, y, s = row[j]
        if s == 0:
            cells += strip_sband_down((x, -1, 1), l)
        else:
            cells += strip_xband_up((x, 1, 0), l)
    return cells


def family(n):
    """canonical forms of H(t) with n cells and m >= 4, and of H(t) with n-1 cells plus a cell."""
    exact, plus = set(), set()
    for target, store in ((n, exact), (n-1, None)):
        for m in range(4, target+1):
            rest = target - m
            for l0 in range(rest+1):
                for l1 in range(rest+1-l0):
                    for r0 in range(rest+1-l0-l1):
                        r1 = rest - l0 - l1 - r0
                        S = H(m, l0, l1, r0, r1)
                        if len(set(S)) != target:
                            continue          # arms collide, not a figure
                        if store is not None:
                            store.add(canon(S))
                        else:
                            Sset = set(S)
                            for c in Sset:
                                for d in nbrs(c):
                                    if d not in Sset:
                                        plus.add(canon(S + [d]))
    return exact, plus


def main(path):
    ext = defaultdict(set)
    for line in open(path):
        if not line.startswith("E "):
            continue
        parts = line.split()
        n = int(parts[1])
        cells = [tuple(int(t) for t in p.split(",")) for p in parts[2:]]
        ext[n].add(canon(cells))
    print("n classes inH inH+1only neither")
    for n in sorted(ext):
        if n < 6:
            print(n, len(ext[n]), "-", "-", "-")
            continue
        exact, plus = family(n)
        a = sum(1 for c in ext[n] if c in exact)
        b = sum(1 for c in ext[n] if c not in exact and c in plus)
        print(n, len(ext[n]), a, b, len(ext[n]) - a - b, flush=True)


if __name__ == "__main__":
    main(sys.argv[1])
