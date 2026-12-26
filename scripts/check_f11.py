"""Reproduce the local one-plane audit for supplement 11, p. 57."""
from collections import Counter
from itertools import combinations

# Nonzero vectors in the six-space. Addition is bitwise XOR.
W = set(range(1, 64))
P = {1, 2, 3, 12, 13, 14, 15}
Q = {8, 16, 24, 33, 41, 49, 57}
R = {1, 8, 9, 18, 19, 26, 27}
replacement = [(2,4,6), (3,12,15), (5,11,14), (7,10,13),
               (16,32,48), (17,40,57), (24,41,49), (25,33,56)]
union = R.union(*replacement)
assert len(union) == 31 and P | Q <= union
H = union - P - Q
assert len(H) == 17


def lines(points):
    return [frozenset((a, b, a ^ b)) for a, b in combinations(sorted(points), 2)
            if b < (a ^ b) and (a ^ b) in points]


def maximum(candidates):
    """Branch on the first chosen line, retaining only disjoint later lines."""
    best = 0
    for i, line in enumerate(candidates):
        tail = [t for t in candidates[i+1:] if line.isdisjoint(t)]
        best = max(best, 1 + maximum(tail))
    return best


# Each plane is a line together with a disjoint affine coset of its vector span.
planes = {line | {t} | {t ^ x for x in line}
          for line in lines(W - H) for t in W - H - line
          if all((t ^ x) not in H for x in line)}
counts = Counter(maximum(lines(H | plane)) for plane in planes)
assert counts == {5: 6, 6: 152}
print(f'{len(planes)} local planes, maximum line counts {dict(sorted(counts.items()))}')
