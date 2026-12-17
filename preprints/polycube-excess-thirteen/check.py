"""Independent two-layer checks in a 3 by 3 footprint. Run with assertions enabled."""

import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "results/code"))
from item04_caps import hull2, mvalue


def masks():
    sites = list(product(range(3), repeat=2))
    for mask in range(1, 512):
        points = {p for i, p in enumerate(sites) if mask >> i & 1}
        K = {(x + i, y + j) for x, y in points for i, j in product(range(2), repeat=2)}
        a = hull2(K)
        d = a - 2 * len(points)
        if d <= 3:
            yield points, K, a, d


def connected(C):
    seen = {next(iter(C))}
    while True:
        new = {
            p
            for p in C - seen
            if any(sum(abs(i - j) for i, j in zip(p, q)) == 1 for q in seen)
        }
        if not new:
            return seen == C
        seen.update(new)


def composite(m):
    return any(m % d == 0 for d in range(2, m) if d * d <= m)


def main():
    pairs = 0
    count = {10: 0, 11: 0, 13: 0}
    for (A, K, a, d), (B, L, b, e) in combinations(masks(), 2):
        if not A & B:
            continue
        U = K | L
        area = hull2(U)
        # Necessary bound using only the first two sums in Lemma L.
        if 3 * (d + e) + 2 * area - a - b > 13:
            continue
        C = {(x, y, 0) for x, y in A} | {(x, y, 1) for x, y in B}
        if not connected(C):
            continue
        pairs += 1
        n = len(C)
        m = mvalue(C)
        if m == 10 and n >= 5:
            count[10] += 1
            w, h = [max(z) - min(z) + 1 for z in zip(*(A | B))]
            assert min(w, h) >= 2 and 2 * w * h == n + 2
        if m == 11 and n >= 7:
            count[11] += 1
            assert (
                any(
                    (n + 2) % d == 0 and composite((n + 2) // d)
                    for d in range(2, n + 2)
                )
                or (n % 2 == 1 and composite((n + 3) // 2))
                or n % 6 == 2
            )
        if m == 13 and n >= 7:
            count[13] += 1
            assert n%4 == 0 or n%6 == 1
    print(pairs, "connected pairs checked", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
