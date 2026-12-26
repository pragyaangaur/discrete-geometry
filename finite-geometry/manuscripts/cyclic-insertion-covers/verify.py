"""Verify cyclic insertion covers using literal tuples and all deletions."""
import itertools
from pathlib import Path
import re


def main():
    path = Path(__file__).with_name("search-results.txt")
    for line in path.read_text().splitlines():
        match = re.fullmatch(
            r"q=(\d+) n=(\d+) L=(\d+) checked=(\d+) found=([01])(?: word=(\d+))?", line)
        assert match, line
        q, n, length, checked, found = map(int, match.groups()[:5])
        if not found:
            assert checked == q ** (length - n)
            continue
        word = tuple(map(int, match[6]))
        assert len(word) == length and all(0 <= x < q for x in word)
        assert word[:n] == (0,) * n
        windows = {tuple(word[(i + j) % length] for j in range(n))
                   for i in range(length)}
        targets = itertools.product(range(q), repeat=n + 1)
        assert all(any(t[:i] + t[i + 1:] in windows for i in range(n + 1))
                   for t in targets)
        print(f"q={q} n={n}: length {length}, {len(windows)} distinct windows, "
              f"all {q ** (n + 1)} targets covered")


if __name__ == "__main__":
    main()
