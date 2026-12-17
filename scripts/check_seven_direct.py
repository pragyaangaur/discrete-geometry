"""Direct replay of ternary words without using incidence representatives."""

from check_seven_defects import (
    read,
    paired,
    amgm,
    test,
    link_polynomial,
    squares,
    frame,
    contraction,
    localization,
    last_square,
)
from collections import Counter


from itertools import combinations
from math import prod


def mixture(word, rows):
    """Evaluate each triple at the first split separating its positions."""
    totals = [0] * 35
    mass = 0
    for weight, code in rows:
        assert type(weight) is int and weight > 0 and len(code) in (7, 25)
        assert all(type(x) is int for x in code)
        mass += weight
        order = code[:7]
        assert sorted(map(abs, order)) == list(range(1, 8))
        cursor = 7
        splits = []

        def visit(lo, hi):
            nonlocal cursor
            if hi - lo <= 2:
                return
            mid, s, t = code[cursor : cursor + 3]
            assert lo < mid < hi and abs(s) <= 1 and abs(t) <= 1 and s * t >= 0
            splits.append((lo, mid, hi, s, t))
            cursor += 3
            visit(lo, mid)
            visit(mid, hi)

        if len(code) > 7:
            visit(0, 7)
        assert not any(code[cursor:])
        positions = {abs(v): j for j, v in enumerate(order)}
        for slot, triple in enumerate(combinations(range(1, 8), 3)):
            ids = [positions[u] for u in triple]
            value = (-1) ** sum(a > b for a, b in combinations(ids, 2)) * prod(
                1 if order[j] > 0 else -1 for j in ids
            )
            if splits:
                i, j, k = sorted(ids)
                value *= next(
                    s if j < m else t
                    for lo, m, hi, s, t in splits
                    if lo <= i < m <= k < hi
                )
            totals[slot] += weight * value
    assert mass > 0 and totals == [mass * (int(d) - 1) for d in word]


def direct(*, determinant=True):
    words = read("seven-spatial-cuts/remaining.json.gz")["ternary"]
    assert len(words) == 22129 and len(set(words)) == len(words)
    assert all(len(word) == 35 and set(word) <= set("012") for word in words)
    certificates = read("final-array/direct.json.gz")
    assert len(certificates) == len(words)
    counts = Counter()
    frame()
    for i, (word, entry) in enumerate(zip(words, certificates)):
        method, *args = entry
        counts[method] += 1
        if method == "pair":
            assert paired(word)
        elif method == "link":
            (mask,) = args
            assert type(mask) is int and 0 < abs(mask) < 128
            squares(link_polynomial(word, mask))
        elif method == "square":
            (mode,) = args
            squares(test(word, mode))
        elif method == "mixture":
            (rows,) = args
            mixture(word, rows)
        elif method == "mean":
            mode, groups = args
            amgm(test(word, mode), groups)
        else:
            assert method == "contraction" and i == 13005
            assert word == "11112112212222220000000002220000000"
            last_square(word)
            if determinant:
                localization(word)
                contraction()
        if i % 2000 == 0:
            print(i, counts, flush=True)
    print(counts)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-determinant", action="store_true",
                        help="Use just the single square for the last class.")
    direct(determinant=not parser.parse_args().skip_determinant)
