"""Check the 42-step obstruction of Paper 148 using integer arithmetic."""
from itertools import combinations


def multiply(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    n, q = 20, 1000
    # The first 40 angles are arctan(1/q). The last two are complementary
    # to n of these angles. The small-angle condition precludes extra turns.
    assert n < q
    a, b = 1, 0
    for _ in range(n):
        a, b = multiply((a, b), (q, 1))
    assert a > 0 and b > 0
    weights = [(1, q)]*(2*n) + [(a, b)]*2
    denominator = q*b
    z = [u*(denominator//v) for u, v in weights]

    # Follow the unit circle by doubling each angle. Record side midpoints
    # with a common denominator, then center on the last two midpoints.
    vertices = [(1, 0, 1)]
    for u, v in weights:
        x, y, d = vertices[-1]
        x, y = multiply((x, y), (v*v-u*u, 2*u*v))
        vertices.append((x, y, d*(u*u+v*v)))
    scale = vertices[-1][2]
    assert vertices[-1] == (scale, 0, scale)
    rows = []
    for axis in (0, 1):
        points = [p[axis]*(scale//p[2]) for p in vertices]
        mid = [i+j for i, j in zip(points, points[1:])]
        rows.append([2*i-mid[-1]-mid[-2] for i in mid])
    v, w = rows
    indices = range(len(z))

    def dot(r, s):
        return sum(t*i*j for t, i, j in zip(z, r, s))

    gram = dot(v, v)*dot(w, w)-dot(v, w)**2
    assert gram > 0

    def evaluate(changed):
        # Rows have entries sqrt(weight_i) times the integer coordinates.
        # Divide the contracted vector's coordinate i by sqrt(weight_i).
        c = [0]*len(z)

        def minor(i, j):
            return z[i]*z[j]*(v[i]*w[j]-w[i]*v[j])

        for i, j, k in combinations(indices, 3):
            factor = 100
            if changed and k < 2*n:
                factor = (100 if k < n else -100 if i >= n else
                          87 if j < n else -87)
            c[i] += factor*minor(j, k)
            c[j] -= factor*minor(i, k)
            c[k] += factor*minor(i, j)
        return dot(c, c)

    bound = 100**2*denominator**2*sum(z)*gram
    assert evaluate(False) == bound
    excess = evaluate(True)-bound
    assert excess > 0
    print("Strict violation verified with 42 steps.")
    print("Relative squared excess in units of 10^-24, rounded down:",
          excess*10**24//bound)


if __name__ == "__main__":
    main()
