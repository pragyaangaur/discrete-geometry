"""Check all connected stacks of three layers in a 3 by 3 footprint
that pass the area and defect bounds for excess thirteen."""

from check import masks, connected, mvalue, hull2


def main():
    layers = list(masks())
    adj = [[] for _ in layers]
    for i, (A, K, a, d) in enumerate(layers):
        for j, (B, L, b, e) in enumerate(layers):
            if j > i or not A & B or 3 * (d + e) > 13:
                continue
            w = 2 * hull2(K | L) - a - b
            if 3 * (d + e) + w > 13:
                continue
            adj[i].append((j, 3 * e + w))
            if i != j:
                adj[j].append((i, 3 * d + w))
    tested = 0
    found = {}
    for j, neighbors in enumerate(adj):
        for i, x in neighbors:
            for k, y in neighbors:
                if i > k or 3 * layers[j][3] + x + y > 13:
                    continue
                C = {
                    (a, b, z) for z, r in enumerate((i, j, k)) for a, b in layers[r][0]
                }
                if len(C) < 7 or not connected(C):
                    continue
                tested += 1
                if mvalue(C) == 13:
                    n = len(C)
                    assert n % 4 == 0 or n % 6 == 1, (n, C)
                    found[n] = found.get(n, 0) + 1
    print(tested, found)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
