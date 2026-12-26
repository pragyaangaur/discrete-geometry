"""Independent literal binary-string deletion check and exact lower-bound search."""
from functools import lru_cache
from pathlib import Path
import json


def deletions(n):
    result = []
    for t in range(2 ** (n + 1)):
        word = format(t, f"0{n + 1}b")
        result.append(frozenset(int(word[:i] + word[i + 1:], 2)
                                for i in range(n + 1)))
    return tuple(result)


def can_hit(constraints, budget):
    @lru_cache(None)
    def visit(remaining, b):
        if not remaining:
            return True
        if b == 0:
            return False
        return any(visit(tuple(d for d in remaining if x not in d), b - 1)
                   for x in remaining[0])

    ordered = tuple(sorted(set(constraints), key=lambda d: (len(d), sorted(d))))
    result = visit(ordered, budget)
    return result, visit.cache_info().misses


def main():
    expected = {3: 4, 4: 6, 5: 12, 6: 20, 7: 40, 8: 70}
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    for n, k in expected.items():
        code = set(data[str(n)])
        assert len(data[str(n)]) == len(code) == k
        assert all(0 <= x < 2**n for x in code)
        constraints = deletions(n)
        assert all(d & code for d in constraints)
        print(f"n={n}: size {k}, all {len(constraints)} targets covered")
        if n <= 5:
            possible, nodes = can_hit(constraints, k - 1)
            assert not possible
            print(f"  size <= {k - 1} excluded in {nodes} memoized states")


if __name__ == "__main__":
    main()
