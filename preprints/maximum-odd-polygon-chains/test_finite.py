"""Finite side-count comparisons for Paper 036."""
from eventual import classes, finite, solve, finite_sign
from closed import offsets
from math import isqrt


def first(n,r):
    k = isqrt(4096*n**3)+1
    return k+(r-k)%(2*n)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # A root-of-unity cancellation that is not a formal identity.
    assert finite_sign(3,9,{(0,0):1,(0,36):2}) == 0
    for n in (3,4):
        for r in range(1,2*n,2):
            k = first(n,r)
            rows = finite(n,k,check=True)
            assert len(classes(rows)) == 1
            assert rows == solve(n,k)
        print("All finite exhaustive comparisons passed for n =",n)
    for n in (5,6,7,8,9,10):
        for r in (range(1,2*n,2) if n%2 else (n-1,n+1)):
            k = first(n,r)
            assert finite(n,k)==offsets(n,k)
        print("All explicit formulas passed for n =",n)
    assert finite(5,10**60+1)==offsets(5,1)
    print("Large integer comparison passed")
