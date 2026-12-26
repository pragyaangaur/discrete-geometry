"""Check both witnesses against all 343 vertices independently of the searches."""
from itertools import product
from pathlib import Path

for q, size, filename in ((6, 34, "witness6_34.txt"), (7, 48, "witness.txt"), (7, 47, "witness47.txt")):
    words = Path(__file__).with_name(filename).read_text().split()
    code = {tuple(map(int, word)) for word in words}
    assert len(words) == len(code) == size
    assert all(len(word) == 3 and all(0 <= x < q for x in word) for word in code)
    identifiers = {}
    for vertex in product(range(q), repeat=3):
        identifier = frozenset(word for word in code if sum(a != b for a, b in zip(vertex, word)) <= 1)
        assert identifier and identifier not in identifiers, (vertex, identifiers.get(identifier))
        identifiers[identifier] = vertex
    assert len(identifiers) == q**3
    print(f"q={q}: {len(code)} codewords, {len(identifiers)} distinct nonempty identifiers")
