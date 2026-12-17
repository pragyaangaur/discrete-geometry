"""Universal containment certificates for the two polygons in Paper 023.

Every vertex is affine in a,b. Each orientation determinant has total
degree at most two. Recover all six coefficients after a=1+A,b=1+B.
"""
from item06_claimC import verts

if not __debug__:
    raise RuntimeError("enable assertions")


def odd(a, b):
    s = a+b
    polygon = [(0,0), (1,0), (0,a+1), (-b,s+2), (-b-1,s+2),
               (-b-1,s+1), (-1,1)]
    cells = [(0,0,0), (-1,0,1)]
    for j in (1,a):
        cells.extend([(-1,j,0), (-1,j,1)])
    for j in (1,b):
        cells.extend([(-j,a+j,0), (-j-1,a+j,1)])
    cells.extend([(-b-1,s+1,0), (-b-1,s+1,1)])
    return polygon, cells


def even(a, b):
    s = a+b
    polygon = [(-1,0), (a,-a), (s+1,-a-1), (s+1,1-a), (1,1), (-1,1)]
    cells = [(0,0,0), (-1,0,1), (-1,0,0), (0,0,1),
             (s,-a-1,1), (s,-a,1)]
    for j in (1,a):
        cells.extend([(j-1,-j,1), (j,-j,0)])
    for j in (1,b):
        cells.extend([(a+j-1,-a,1), (a+j,-a,0)])
    return polygon, cells


def determinants(shape, A, B):
    polygon, cells = shape(1+A, 1+B)
    vertices = [v for p in cells for v in verts(p)]
    for (x,y),(u,v) in zip(polygon, polygon[1:]+polygon[:1]):
        for i,j in polygon+vertices:
            yield (u-x)*(j-y)-(v-y)*(i-x)


def verify(shape):
    samples = [list(determinants(shape,A,B))
               for A,B in [(0,0),(1,0),(0,1),(2,0),(0,2),(1,1)]]
    for c,x,y,u,v,w in zip(*samples):
        xx,yy = u-2*x+c, v-2*y+c
        # Twice the coefficients in order 1,A,B,A^2,B^2,AB.
        coeff = [2*c, 2*(x-c)-xx, 2*(y-c)-yy, xx, yy, 2*(w-x-y+c)]
        assert min(coeff) >= 0, coeff
    print(shape.__name__, len(samples[0]), "nonnegative polynomials")


if __name__ == "__main__":
    verify(odd)
    verify(even)
