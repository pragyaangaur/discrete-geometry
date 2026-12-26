"""Independently verify the source's 52-row strength-five array."""
from itertools import combinations

rows = [0,11,12,18,21,31,39,42,45,49,54,56,67,70,77,84,89,90,96,101,105,110,115,124,
        127,129,135,142,147,148,152,157,162,164,169,181,187,190,194,197,200,203,209,215,
        222,227,236,239,240,246,250,253]
assert len(rows) == len(set(rows)) == 52 and all(0 <= r < 256 for r in rows)
for columns in combinations(range(8),5):
    mask = sum(1<<i for i in columns)
    assert len({r&mask for r in rows}) == 32, columns
weights = [sum((r>>i)&1 for r in rows) for i in range(8)]
assert weights == [27,26,27,26,26,26,27,27]
assert sum(2*w!=len(rows) for w in weights)==4
print(f"52 distinct rows; all 56 projections complete; column weights {weights}")
