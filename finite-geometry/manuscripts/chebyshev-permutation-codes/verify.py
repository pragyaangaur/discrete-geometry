"""Independent exact verification of the 35-word Chebyshev code."""
from itertools import combinations

reps = [tuple(map(int, w)) for w in ("1234675", "1763542", "1724653", "1547263", "1436257")]
code = {w[i:] + w[:i] for w in reps for i in range(7)}
assert len(code) == 35
assert all(set(w) == set(range(1, 8)) for w in code)
assert all(w[i:] + w[:i] in code for w in code for i in range(7))
distances = [max(abs(x-y) for x,y in zip(p,q)) for p,q in combinations(code, 2)]
assert len(distances) == 595 and min(distances) == 4
low_positions = {tuple(i for i,a in enumerate(w) if a <= 4) for w in code}
assert len(low_positions) == 35
print(f"{len(code)} permutations, {len(distances)} unordered pairs, minimum distance {min(distances)}, cyclic invariant")
