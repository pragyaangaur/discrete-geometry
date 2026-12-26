"""Verify the witness directly from the order of all unordered symbol pairs."""
from itertools import combinations
from collections import Counter

words = ['1234567', '5432716', '3652174', '7234561', '2671543',
         '4637125', '5641723', '7135642']
assert len(set(words)) == 8
assert all(sorted(w) == list('1234567') for w in words)

def distance(a, b):
    return sum((a.index(i) < a.index(j)) != (b.index(i) < b.index(j))
               for i, j in combinations('1234567', 2))

counts = Counter(distance(a, b) for a, b in combinations(words, 2))
assert min(counts) == 11
print('Witness size:', len(words), 'distance counts:', dict(sorted(counts.items())))
