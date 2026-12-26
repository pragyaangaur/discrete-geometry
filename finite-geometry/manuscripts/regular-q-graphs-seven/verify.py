"""Independent binary instance of the 2-regular q-graph construction."""
from itertools import combinations


def mul(a, b):
    """F16 with modulus x^4+x+1 and coefficients encoded in four bits."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return result


def inv(a):
    assert a
    return next(b for b in range(1, 16) if mul(a,b)==1)


def symp(x,y):
    # Coordinate pairs (0,1), (2,3), minus equals plus over F2.
    bit=lambda v,i:(v>>i)&1
    return ((bit(x,0)&bit(y,1)) ^ (bit(x,1)&bit(y,0))
            ^ (bit(x,2)&bit(y,3)) ^ (bit(x,3)&bit(y,2)))


def main():
    # Encode the product U x W as z + 8w.
    N={}
    for x in range(1,128):
        z,w=x%8,x//8
        if z:
            c=mul(w,inv(z))
            N[x]={a+8*mul(c,a) for a in range(8)}
        else:
            N[x]={8*b for b in range(16) if symp(w,b)==0}
        assert len(N[x])==8 and 0 in N[x] and x in N[x]
        assert all(a^b in N[x] for a in N[x] for b in N[x])
    assert all((y in N[x])==(x in N[y]) for x in N for y in N)
    edges={tuple(sorted((x,y,x^y))) for x in N for y in N[x] if y and y!=x}
    for edge in edges:
        assert all(y in N[x] for x in edge for y in edge)
    for x in N:
        assert {x}|{y for e in edges if x in e for y in e}==N[x]-{0}
    print("All 127 closed neighbourhoods are 3-dimensional binary subspaces.")
    print("All point-pair incidences checked for symmetry.")
    print(f"All {len(edges)} projective line edges checked; every closed neighbourhood is recovered.")


if __name__=="__main__":
    main()
