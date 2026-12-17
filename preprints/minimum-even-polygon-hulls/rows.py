"""Check Theorem 8 of Paper 041 by integer polynomial arithmetic.

With argument k, output coefficients of the critical translation in powers
of exp(2 pi i/k), or the obstructing characteristic. Does not test geometry.
"""
import sys
from functools import lru_cache


def remainder(poly, divisor):
    result = list(poly)
    assert divisor[-1] == 1
    while len(result) >= len(divisor):
        start = len(result)-len(divisor)
        c = result.pop()
        if c:
            for i, d in enumerate(divisor[:-1]):
                result[start+i] -= c*d
    return result


@lru_cache(None)
def cyclotomic(k):
    # Divide T^k - 1 by the lower cyclotomic factors.
    f = [-1]+[0]*(k-1)+[1]
    for m in range(1, k):
        if k % m:
            continue
        divisor = cyclotomic(m)
        quotient = []
        while len(f) >= len(divisor):
            start = len(f)-len(divisor)
            c = f.pop()
            quotient.append(c)
            for i, d in enumerate(divisor[:-1]):
                f[start+i] -= c*d
        assert not any(f)
        f = quotient[::-1]
    return f


def critical(k):
    if k < 8 or k % 2:
        raise ValueError("expected even k >= 8")
    m, j = k//2, (k+2)//6
    roots = cyclotomic(k)
    r = [0]*k
    if m % 3 == 0:
        r[j] = 1
    else:
        p = next(d for d in range(2, m+1) if m % d == 0)
        t = m
        while t % p == 0:
            t //= p
        if t == 1:
            assert sum(c*(-1)**i for i, c in enumerate(roots)) % p == 0
            assert (1-2*(-1)**j) % p != 0
            return p
        q = next(d for d in range(2, t+1) if t % d == 0)
        a = pow(p, -1, q)
        b = (1-a*p)//q
        assert a*p+b*q == 1
        # Compute conjugate r = (1-2z)/(1-w), then reflect exponents.
        for d, coeff in [(p, a), (q, b)]:
            for i in range(d):
                for l in range(i*(m//d)):
                    r[(-2*j*l) % k] += coeff
                    r[(-2*j*l-j) % k] -= 2*coeff
    for e, scale in [(0, 1), (j, 2)]:
        f = [r[i]+r[(2*e-i) % k] for i in range(k)]
        f[e] -= scale
        assert not any(remainder(f, roots)), k
    return r


if __name__ == "__main__":
    if len(sys.argv) == 2:
        print(critical(int(sys.argv[1])))
    else:
        cases = [critical(k) for k in range(8, 402, 2)]
        ok = sum(isinstance(x, list) for x in cases)
        print(f"{len(cases)} even k checked, {ok} translations, {len(cases)-ok} obstructions.")
