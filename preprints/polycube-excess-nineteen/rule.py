from math import isqrt


def allowed(a, b, c, r):
    if r == 4:
        return b >= 3
    if r == 5:
        return a <= 3
    if r == 6:
        return (a == 2 and b <= 4) or a == b == 3
    if r == 7:
        return (a, b) in [(2, 3), (2, 5), (3, 3)] or (a, b, c) in [(2, 2, 5), (2, 4, 5)]
    if r == 8:
        return (a, b) == (2, 3)
    if r == 9:
        return (a, b) == (2, 4) or (a, b) == (2, 3) and c <= 4
    return False


def triples(k):
    for a in range(2, isqrt(k) + 1):
        if a**3 > k:
            break
        if k % a:
            continue
        for b in range(a, isqrt(k // a) + 1):
            if k % (a * b) == 0:
                yield a, b, k // (a * b)


def witness(n):
    for r in range(4, 10):
        for a, b, c in triples(n + r):
            if c >= 3 and allowed(a, b, c, r):
                return a, b, c, r
