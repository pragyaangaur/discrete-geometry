"""Check Lemma 4 of the paper: a structure with k colours has at most 4k - 3 segments.

Lists structures directly for every edge distribution, not only balanced ones.
Exits with status 1 if a bound is exceeded or, once n is large enough to reach it
(n >= 4k - 2), not attained.  Usage: python check_segments.py MAX_N
"""
import re
import sys
import count_fixed
from count_by_trees import trees

# Reuse count_fixed's search, but have it hand over each accepted colouring.
source = open(count_fixed.__file__, encoding="utf-8").read().split('if __name__')[0]
source, n_sub = re.subn(r"return acyclic\(ch\)", "return acyclic(ch) and keep(edges, ch)", source)
assert n_sub == 1
best = {}


def keep(edges, ch):
    at = {}
    for colour, (mask, _) in enumerate(ch):
        for i, e in enumerate(edges):
            if mask >> i & 1:
                for v in e:
                    at.setdefault(v, []).append(colour)
    plain = sum(len(x) == 2 and x[0] == x[1] for x in at.values())
    k = len(ch)
    best[k] = max(best.get(k, 0), len(edges) - plain)
    return 1


space = {"keep": keep, "__name__": "listing"}
exec(source, space)
for n, level in trees(int(sys.argv[1])):
    for m in space["partitions"](n - 1):
        if 1 <= len(m) <= 3:
            for adj in level:
                space["colourings"](adj, m)
bad = 0
for k in (1, 2, 3):
    seen, bound = best.get(k, 0), 4 * k - 3
    reachable = int(sys.argv[1]) >= bound + 1
    ok = seen <= bound and (seen == bound or not reachable)
    bad += not ok
    print(f"{k} colours: most segments seen {seen}, bound {bound}", "ok" if ok else "FAIL")
raise SystemExit(bool(bad))
