"""Build the exact vertical change from paired downward choices.
Exponents denote powers of exp(2*pi*i/k), with i the imaginary unit.
The geometry of the rows requires sufficiently large k.
"""

from collections import Counter
from math import gcd
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def legs(k):
    if k < 9 or k % 6 != 3:
        raise ValueError("Use odd multiples of three at least 9")
    m = k // 3
    l = (m - 1) // 2
    q = k // gcd(k, l)
    a = (k - 1) // 2

    def pos(i):
        return 4 * min(i % k, (-i) % k) < k

    def triple(i):
        return [i % k, (i + m) % k, (i + 2 * m) % k]

    # Y = 1+(2+w^a+w^-a)/(w^l+w^-l).
    C = Counter({0: 1})
    for j in range(1, q, 2):
        for h in (0, 0, a, -a):
            C[(l * (1 + 2 * j) + h) % k] -= 1

    def sums():
        p = sum(v for i, v in C.items() if pos(i))
        return p, sum(C.values()) - p

    # A geometric series in w^(2l) adjusts the coefficient sum mod 3.
    if sum(C.values()) % 3:
        assert q % 3
        v = next(i for i in range(3) if (sum(C.values()) + q * i) % 3 == 0)
        for j in range(q):
            C[2 * l * j % k] += v
    p, n = sums()
    c = (p + n) // 3
    for i in triple(0):
        C[i] -= n - c
    for i in triple(a):
        C[i] -= p - c
    assert sums() == (0, 0)
    out = []
    for side in (True, False):
        plus = [i for i, v in C.items() if pos(i) == side for _ in range(v)]
        minus = [i for i, v in C.items() if pos(i) == side for _ in range(-v)]
        assert len(plus) == len(minus)
        for i, j in zip(plus, minus):
            # At B the physical step is -i times the power.
            out.append(("B", j, i) if side else ("A", i, j))
    # Multiply the representation by the denominator and reduce the
    # difference from the target modulo Phi_k.
    D = Counter()
    for typ, i, j in out:
        assert pos(i) == pos(j) == (typ == "B")
        for h in (l, -l):
            D[(i + h) % k] += 1 if typ == "A" else -1
            D[(j + h) % k] -= 1 if typ == "A" else -1
    for h in (0, 0, a, -a, l, -l):
        D[h % k] -= 1
    f = cyclotomic(k)
    for j in reversed(range(k - len(f) + 1)):
        b = D[j + len(f) - 1]
        for i, x in enumerate(f):
            D[i + j] -= b * x
    assert not any(D.values())
    return out


from functools import lru_cache


@lru_cache(None)
def cyclotomic(n):
    p = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        f = cyclotomic(d)
        q = [0] * (len(p) - len(f) + 1)
        for j in reversed(range(len(q))):
            q[j] = p[j + len(f) - 1]
            for i, x in enumerate(f):
                p[i + j] -= q[j] * x
        assert not any(p)
        p = q
    return p


if __name__ == "__main__":
    if len(sys.argv) == 2:
        for t in legs(int(sys.argv[1])):
            print(*t)
    else:
        for k in range(9, 304, 6):
            print(k, len(legs(k)))
