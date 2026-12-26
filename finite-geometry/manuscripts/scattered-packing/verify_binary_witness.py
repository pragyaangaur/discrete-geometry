"""Reconstruct the source orbit and check projective incidence in GF(2^12)."""
from collections import Counter
from itertools import combinations

DEGREE = 12
ORDER = 1 << DEGREE
MODULUS = (1 << 12) | (1 << 6) | (1 << 4) | (1 << 1) | 1
POINTS = 273

def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & ORDER:
            a ^= MODULUS
    return result

def power(a, n):
    result = 1
    while n:
        if n & 1:
            result = multiply(result, a)
        a = multiply(a, a)
        n >>= 1
    return result

def main():
    omega = 2
    exponents = [power(omega, i) for i in range(ORDER - 1)]
    assert set(exponents) == set(range(1, ORDER))
    assert power(omega, ORDER - 1) == 1
    log = {x: i for i, x in enumerate(exponents)}
    # All nonzero residues are powers of omega and hence units.
    # This also establishes irreducibility of the modulus.
    beta = power(omega, 585)
    assert power(beta, 3) == beta ^ 1
    basis = [1, beta, multiply(beta, beta),
             omega, multiply(omega, beta), multiply(omega, multiply(beta, beta))]
    U = {0}
    for v in basis:
        U |= {u ^ v for u in U}
    assert len(U) == 64

    def phi(x):
        return multiply(power(omega, 24), power(x, 8))

    def project(X):
        return {log[x] % POINTS for x in X if x}

    sets = []
    current = U
    for i in range(4):
        assert len(current) == 64
        points = project(current)
        assert len(points) == 63
        sets.append(points)
        current = {phi(x) for x in current}
    assert current == U
    assert all(S.isdisjoint(T) for S, T in combinations(sets, 2))
    complement = set(range(POINTS)) - set.union(*sets)
    baer = { (4 + 65*i) % POINTS for i in range(63) }
    assert complement == baer and len(baer) == 21

    # The trace-zero line from GF(4096) to GF(16), and its Singer translates.
    line0 = {i % POINTS for i, x in enumerate(exponents)
             if x ^ power(x, 16) ^ power(x, 256) == 0}
    assert len(line0) == 17
    assert Counter((x-y) % POINTS for x in line0 for y in line0 if x != y) == {
        i: 1 for i in range(1, POINTS)
    }
    lines = [{(x + i) % POINTS for x in line0} for i in range(POINTS)]
    for S in sets:
        assert Counter(len(S & line) for line in lines) == {3: 210, 7: 63}
    assert Counter(len(complement & line) for line in lines) == {1: 252, 5: 21}
    print("basis:", basis)
    print("trace-zero line:", sorted(line0))
    for i, S in enumerate(sets):
        print("orbit", i, sorted(S))
    print("complement:", sorted(complement))
    print("Verified primitive polynomial, four disjoint 63-point sets, all 273 lines and the 21-point Baer complement.")

if __name__ == "__main__":
    main()
