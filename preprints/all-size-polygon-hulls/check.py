"""Numerical regression checks, independent of the proof. Run with Python 3."""
from math import cos, sin, pi, tan, fsum
from random import Random


def cross(a, b):
    return a.real*b.imag - a.imag*b.real


def unit(theta):
    return complex(cos(theta), sin(theta))


def hull(points):
    points.sort(key=lambda z: (z.real, z.imag))
    def chain(seq):
        out = []
        for z in seq:
            while len(out) >= 2 and cross(out[-1]-out[-2], z-out[-1]) <= 0:
                out.pop()
            out.append(z)
        return out[:-1]
    return chain(points)+chain(reversed(points))


def direct(k, word):
    t = pi/k
    r = 0.5/cos(t)
    radii = [[r*unit((2*i+1-j)*t) for i in range(k)] for j in (0, 1)]
    pts, z = [], 0j
    for i, l in enumerate(word+[None]):
        pts.extend(z+v for v in radii[i%2])
        if len(pts) > 50000:
            pts = hull(pts)
        if l is not None:
            assert l%2 == i%2
            z += unit(l*t)
    h = hull(pts)
    return fsum(cross(z, h[i-1]) for i,z in enumerate(h))*(-1)


def unpack(x):
    out = []
    for i in range(len(x)-1):
        if x[i] >= 0 and x[i+1] >= 0:
            out.append(i)
        out += [i+1, i]*max(x[i+1], 0)
    return out


def scores(k, x):
    t = pi/k
    s, c, r = sin(t), cos(t/2), 0.5/cos(t)
    delta = r*r*s*(1-cos(t))
    C = 2*r*c+(-1)**((k-1)//2)*delta
    D = 4*c*(r if k%4 == 1 else 0.5)
    counts = [1+a+b for a,b in zip(x,x[1:])]
    N = sum(counts)
    T = 0j
    terms = []
    for i, count in enumerate(counts):
        z = count*unit(i*t)
        terms.append(cross(T,z))
        T += z
    if N%2:
        close = max(2*r*c*cross(T,unit((j+0.5)*t))+(-1)**j*delta for j in range(2*k))
    else:
        close = max(2*r*cross(T,unit(j*t)) for j in range(1,2*k,2))
    lam = D-2*C
    correction = fsum(-s*j*j+lam*j+(s+lam)*max(-j,0) for j in x[1:-1])
    return k*tan(t)/2+N*C+fsum(terms)+close+correction


def test():
    rng = Random(1729)
    count, err = 0, 0.
    for k in (101,103,201,203,1025,1027):
        for end in (0,-1):
            for mode in range(4 if k<1000 else 1):
                x = [0]* (k+1)
                x[-1] = end
                for j in range(3,k-2,4):
                    if mode == 0:
                        x[j], x[j+1] = rng.choice([(-1,1),(1,-1)])
                    if mode == 1:
                        x[j] = -1
                    if mode == 2:
                        x[j] = 2
                    if mode == 3:
                        x[j], x[j+2] = -1,1
                word = unpack(x)
                value = direct(k,word)
                predicted = scores(k,x)
                diff = abs(value-predicted)/value
                assert diff < 1e-10, (k,len(word),mode,value,predicted,diff)
                count += 1
                err = max(err,diff)
    print(count,'hulls, max relative error',err)


if __name__ == '__main__':
    test()
