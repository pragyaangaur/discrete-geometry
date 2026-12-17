"""Exact interval certificate for the finite part of the bridge theorem."""
from functools import lru_cache
from math import isqrt


def top(n):
    q, r = divmod(n-1, 3)
    return (q+3)**(3-r)*(q+4)**r - 3*(n-1) - 21


def low(n):
    a = n//12
    return 6*(a+1)**2*(n-8*a-10)


@lru_cache(1000)
def chunks(k, pad):
    """Consecutive intervals of six times hull volume. Padding supports n <= 5k/3."""
    q = (k-1)//3
    out = []
    for b in range(q-3, q+5):
        for c in range(q-3*isqrt(q)-3, (k-b-1)//2+1):
            if pad and 6*((c-1)//2) < (2*k)//3:
                continue
            a = k-1-b-c
            assert min(a,c) >= 2 and b >= 13
            F = (a+3)*(b+3)*(c+3)-3*(k-1)-21
            H = (a*(c-1)+b-1)//(c-1+b)
            assert 1 <= H < a and (H-1)*b+1 <= (a-H)*(c-1)
            for h in range(1,H+1):
                x = F-h*(b+3)
                out.append((x+(12 if pad else 0),x+b-1))
    merged = []
    for x,y in sorted(out):
        if merged and merged[-1][1]+1 >= x:
            merged[-1] = (merged[-1][0],max(merged[-1][1],y))
        else:
            merged.append((x,y))
    return merged


def check(n):
    q,r = divmod(n-1,3)
    u = low(n)
    maximum = top(n)
    D = [2*q+7,3*q+11,3*q+13][r]
    intervals = [(maximum-D,maximum)]  # Paper 009
    if r == 0:
        # Extra value with h = u in the notation of the manuscript.
        a,b,c,h,t = (q,q,q,4,q//2-1) if q%2 == 0 else (q+1,q,q-1,2,(q-1)//2)
        assert (a-h)*(c-1) >= h and 0 <= t <= b
        x = (a+3)*(b+3)*(c+3)-3*(n-1)-21-h*(3+t)
        assert maximum-x == 2*q+8
        intervals.append((x,x))
    intervals.extend(chunks(n,False))
    for k in range(n-1,n*3//5,-1):
        if top(k) < u:
            break
        assert 0 < n-k <= (2*k)//3
        intervals.extend(chunks(k,True))
    p = u
    for x,y in sorted(intervals):
        assert x <= p, (n,p,x)
        p = max(p,y+1)
    assert p == maximum+1
    return maximum-u+1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    print(sum(check(n) for n in range(144,1280)), "integer pairs covered")
