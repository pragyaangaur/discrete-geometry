"""Decision procedure from the combined spectrum results, for n >= 12."""

from pathlib import Path
import sys
from math import isqrt
import importlib.util
from rule import triples, witness

spec = importlib.util.spec_from_file_location(
    "templates",
    Path(__file__).resolve().parent.parent / "polycube-templates" / "rule.py",
)
templates = importlib.util.module_from_spec(spec)
spec.loader.exec_module(templates)


def composite(k):
    return any(k % d == 0 for d in range(2, isqrt(k) + 1))


def product3(k):
    return next(triples(k), None) is not None


def maximum(n):
    q, r = divmod(n - 1, 3)
    return (q + 3) ** (3 - r) * (q + 4) ** r - 3 * (n - 1) - 21 - 6 * n


def missing19(n):
    return (
        n % 12 == 9
        and n % 9 != 3
        and n % 5 != 3
        and not composite((n + 5) // 2)
        and not product3(n + 4)
    )


def occurs(n, m):
    if n < 12:
        raise ValueError("Requires at least twelve cells")
    if m < 0 or m > maximum(n):
        return False
    if m >= 20 or m in (0, 6, 9, 12, 15, 18):
        return True
    if m == 3:
        return composite(n + 1)
    if m == 5:
        return product3(n + 1)
    if m == 8:
        return n % 4 == 1
    if m == 10:
        return product3(n + 2)
    if m == 11:
        return product3(n + 2) or n % 2 == 1 and composite((n + 3) // 2) or n % 6 == 2
    if m == 13:
        return n % 4 == 0 or n % 6 == 1
    if m == 14:
        return (
            any(b >= 3 for a, b, c in triples(n + 3))
            or any(a <= 3 for a, b, c in triples(n + 4))
            or (n + 5) % 4 == 0
            or (n + 5) % 9 == 0
            or (n + 7) % 6 == 0
        )
    if m in (16, 17):
        return templates.occ(m, n)
    if m == 19:
        return not missing19(n)
    return False


if __name__ == "__main__":
    n = int(sys.argv[1])
    print("Maximum excess", maximum(n))
    print("Missing within range", [m for m in range(20) if not occurs(n, m)])
