"""Independent exhaustive verification of Contribution 42's two witnesses."""
from itertools import product

CODES = {
    5: "014 023 030 043 044 101 104 112 121 134 210 223 231 242 300 313 321 332 401 402 424 440 443",
    6: "011 012 025 040 054 101 115 134 142 143 153 202 205 214 221 230 245 304 311 320 323 350 400 413 432 434 441 455 503 510 522 533 535 544 551",
}

for q, encoded in CODES.items():
    code = [tuple(map(int, word)) for word in encoded.split()]
    assert all(len(word) == 3 and all(0 <= x < q for x in word) for word in code)
    assert len(code) == len(set(code)) == {5: 23, 6: 35}[q]
    signatures = set()
    for vertex in product(range(q), repeat=3):
        signature = frozenset(word for word in code if sum(a != b for a, b in zip(vertex, word)) <= 1)
        assert signature and signature not in signatures, (q, vertex, signature)
        signatures.add(signature)
    assert len(signatures) == q**3
    print(f"q={q}: {len(code)} codewords, {len(signatures)} distinct nonempty identifiers")
