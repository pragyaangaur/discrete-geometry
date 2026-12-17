"""Run from this folder with Python 3.10+ and assertions enabled."""

from pathlib import Path
from functools import lru_cache
import sys
import json

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "results/code"))
from item04_caps import mvalue


def roofs():
    records = []
    for m, a, b, u, v, j in json.load(open("roofs.json")):
        N = a * b
        assert len(u) == len(v) == N and j >= 0
        C = [
            (i % a, i // a, z)
            for i in range(N)
            for z in range(-int(u[i]), int(v[i]) + 1)
        ]
        assert mvalue(C) + 6 * j == m, (m, a, b, u, v, j)
        H = 2 + (j + N - 2) // (N - 1) if j else 1
        records.append((m, N, len(C) + (H - 1) * N - j))
    return records


def direct():
    values = set()
    for line in open("witnesses.txt"):
        n, m, *pts = line.split()
        C = set()
        for s in pts:
            p = tuple(map(int, s.split(",")))
            assert len(p) == 3 and p not in C
            assert not C or any(sum(abs(x - y) for x, y in zip(p, q)) == 1 for q in C)
            C.add(p)
        assert len(C) == int(n) and mvalue(C) == int(m)
        values.add((int(n), int(m)))
    return values


def W(n):
    q, r = divmod(n - 1, 3)
    return (q + 3) ** (3 - r) * (q + 4) ** r - 3 * (n - 1) - 21


@lru_cache(None)
def family(k, pad):
    # pad level p indicates B//2*(c-1)//2 >=p
    q, r = divmod(k - 1, 3)
    out = (
        [(W(k) - [2 * q + 7, 3 * q + 11, 3 * q + 13][r], W(k))]
        if not pad and k >= 12
        else []
    )
    for b in range(1, k - 4):
        for c in range(2, k - b - 2):
            a = k - b - c - 1
            F = (a + 3) * (b + 3) * (c + 3) - 3 * (k - 1) - 21
            if c == 2 and pad:
                continue
            Bmin = 2 * ((pad + (c - 1) // 2 - 1) // ((c - 1) // 2)) if pad else 0
            if Bmin > b:
                continue
            for h in range(1, a):
                z = (a - h) * (c - 1)
                if z < h:
                    break
                tmin = ((h - 1) * b + (z - 2)) // (z - 1) if z > 1 else 0
                if tmin <= b - Bmin:
                    x = F - h * (b + 3)
                    out.append((x + Bmin, x + b - tmin))
                if k < 35:
                    for u in range(1, h + 1):
                        for t in range(b - Bmin + 1):
                            v = F - 3 * h - min(t * z, (h - u) * b + u * t)
                            out.append((v, v))
    return merge(out)


def merge(out):
    r = []
    for x, y in sorted(out):
        if r and r[-1][1] + 1 >= x:
            r[-1] = (r[-1][0], max(r[-1][1], y))
        else:
            r.append((x, y))
    return r


@lru_cache(None)
def heads(a, b):
    # base a x b, cap upper anchored at (0,0) through i,j
    out = {(0, 0): 0}
    for i in range(a):
        for j in range(b):
            # upper face interval on y=0 from x=0..i, on y=j from x=0..k
            for l in range(i + 1) if j else [i]:
                area = (i + l) * j
                d = (
                    6
                    + 3 * (a - 1 + b - 1 + i + j)
                    + 2 * (a - 1) * (b - 1)
                    + (a - 1) * j
                    + (b - 1) * i
                    + area
                )
                p = (
                    sum(i + 1 - ((i - l) * y + j - 1) // j for y in range(j + 1))
                    if j
                    else i + 1
                )
                need = 1 + (i > 0) + (j > 0) + (j > 0 and l > 0)
                out[d, need] = max(out.get((d, need), 0), p)
    return out


@lru_cache(None)
def pairs(a, b):
    out = {}
    for (d, i), x in heads(a, b).items():
        for (e, j), y in heads(a, b).items():
            key = d + e, i + j
            out[key] = max(out.get(key, 0), x + y)
    return out


def boxes(n):
    vals = set()
    for a in range(2, 5):
        for b in range(2, min(n // a, 10) + 1):
            N = a * b
            for (d, i), x in pairs(a, b).items():
                for H in range(max(1, (n - x + N - 1) // N), n - 2 * N + 3 - i):
                    vals.add(6 * N * H + d - 6 * n)
                if N + i <= n <= N + x:
                    vals.add(6 * N + d - 6 * n)
    return vals


def check(n, records, explicit):
    q, r = divmod(n - 1, 3)
    vals = boxes(n)
    vals.update(m for m, N, n0 in records if n >= n0 and (n - n0) % N == 0)
    vals.update(m for k, m in explicit if k == n)
    vals.update(range(6, 3 * ((n - 1) // 2) * (n // 2) + 1, 3))
    if r == 0 and q >= 8:
        vals.add(W(n) - 6 * n - 2 * q - 8)
    intervals = [(x, x) for x in vals]
    for p in [0, 1, 2, 4, 8, 16, 32, 64, 128]:
        for k in range(max(6, n - p), n + 1 if not p else n - p // 2):
            if W(k) - 6 * n < 17 * n and n >= 35:
                continue
            assert 0 <= n - k <= p
            intervals.extend((x - 6 * n, y - 6 * n) for x, y in family(k, p))
    cursor = 20
    for x, y in sorted(intervals):
        assert x <= cursor, (n, cursor, x)
        cursor = max(cursor, y + 1)
    assert cursor == W(n) - 6 * n + 1
    return [m for m in (14, 16, 17, 19) if m not in vals]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    records = roofs()
    explicit = direct()
    print(
        len(records),
        "roof templates and",
        len(explicit),
        "individual examples verified",
        flush=True,
    )
    missing = {m: [] for m in (14, 16, 17, 19)}
    for n in range(12, 144):
        for m in check(n, records, explicit):
            missing[m].append(n)
    print("All excesses from 20 to M(n) covered for 12 through 143 cells")
    print("Remaining small cases", missing)
    from math import lcm

    for m in (14, 16, 17, 19):
        period = lcm(*(N for v, N, x in records if v == m))
        assert all(x < 144 for v, N, x in records if v == m)
        gaps = [
            n
            for n in range(period)
            if not any(m == v and (n - x) % N == 0 for v, N, x in records)
        ]
        print(m, "uncovered by roofs modulo", period, gaps)
