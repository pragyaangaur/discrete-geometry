"""Count maximum-volume polycubes using paper 008's tree criterion.

This ASSUMES the paper's theorem: colour the edges
of a tree with d axes so that counts are balanced, every colour lies on a single
path, and the "colour i's path contains colour j" relation has no directed cycle.

Usage: python count_by_trees.py DIMENSION MAX_N
"""
import sys
import time


def rooted_code(adj, v, parent):
    return "(" + "".join(sorted(rooted_code(adj, w, v) for w in adj[v] if w != parent)) + ")"


def tree_code(adj):
    return min(rooted_code(adj, v, -1) for v in range(len(adj)))


def coloured_code(adj, v, parent, name):
    """Canonical text of an edge-coloured rooted tree; name maps colour -> label."""
    return "(" + "".join(sorted(name[c] + coloured_code(adj, w, v, name)
                                for w, c in adj[v] if w != parent)) + ")"


def trees(max_n):
    level = {"()": [[]]}
    for n in range(1, max_n + 1):
        yield n, list(level.values())
        bigger = {}
        for adj in level.values():
            for v in range(n):
                new = [list(x) for x in adj] + [[v]]
                new[v].append(n)
                bigger.setdefault(tree_code(new), new)
        level = bigger


def colourings(adj, d):
    """Yield (edges, colour of each edge) meeting the criterion."""
    n = len(adj)
    edges = [(v, w) for v in range(n) for w in adj[v] if v < w]
    index = {e: i for i, e in enumerate(edges)}
    m = n - 1
    paths = set()                       # edge masks of all paths

    def walk(v, parent, mask):
        if mask:
            paths.add(mask)
        for w in adj[v]:
            if w != parent:
                walk(w, v, mask | 1 << index[min(v, w), max(v, w)])

    for v in range(n):
        walk(v, -1, 0)
    paths = sorted(paths, key=lambda p: bin(p).count("1"))
    span = {}

    def span_of(mask):
        """Smallest path containing the mask, or None."""
        if mask not in span:
            span[mask] = next((p for p in paths if p & mask == mask), None)
        return span[mask]

    q, r = divmod(m, d)
    blocks = [0] * d

    def acyclic():
        left = [b for b in blocks if b]
        while left:
            for b in left:
                if not any(span_of(b) & c for c in left if c != b):
                    left.remove(b)
                    break
            else:
                return False
        return True

    def place(e):
        if e == m:
            if acyclic():
                colour = [next(i for i, b in enumerate(blocks) if b >> k & 1)
                          for k in range(m)]
                yield colour
            return
        full = sum(1 for b in blocks if bin(b).count("1") == q + 1) if r else 0
        for i in range(d):
            size = bin(blocks[i]).count("1")
            if size < q or (size == q and full < r):
                new = blocks[i] | 1 << e
                if span_of(new) is not None:
                    old, blocks[i] = blocks[i], new
                    yield from place(e + 1)
                    blocks[i] = old
            if size == 0:
                break                   # empty colours are interchangeable

    for colour in place(0):
        yield edges, colour


def class_code(n, edges, colour, d):
    """Canonical form up to tree isomorphism and renaming of colours."""
    adj = [[] for _ in range(n)]
    for (v, w), c in zip(edges, colour):
        adj[v].append((w, c))
        adj[w].append((v, c))
    best = None
    for root in range(n):
        code = relabel_min(adj, root, d)
        if best is None or code < best:
            best = code
    return best


def relabel_min(adj, root, d):
    from itertools import permutations
    return min(coloured_code(adj, root, -1, name)
               for name in permutations("abcdefgh"[:d]))


if __name__ == "__main__":
    d, max_n = int(sys.argv[1]), int(sys.argv[2])
    start = time.time()
    for n, level in trees(max_n):
        total = 0
        for adj in level:
            classes = {class_code(n, e, c, d) for e, c in colourings(adj, d)}
            total += len(classes)
        print(f"d={d} n={n:2d} trees={len(level):5d} maximisers={total} "
              f"({time.time() - start:.0f}s)", flush=True)
