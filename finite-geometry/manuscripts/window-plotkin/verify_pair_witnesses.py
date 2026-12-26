from itertools import product
import random
def cross(a,b,q):
    return tuple((a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3])%q for i in range(3))
def norm(v,q):
    s=next(x for x in v if x)
    return tuple(x*pow(s,-1,q)%q for x in v)
def dot(a,b,q):
    return sum(x*y for x,y in zip(a,b))%q
def witness(q,n):
    points=sorted({norm(v,q) for v in product(range(q),repeat=3) if any(v)})
    r=random.Random(q*1000+n)
    for _ in range(100000):
        h=r.sample(points,n)
        g=[cross(h[i-1],h[i],q) for i in range(n)]
        if all(any(cross(g[i],g[(i+1)%n],q)) for i in range(n)):
            assert len({norm(cross(g[i],g[(i+1)%n],q),q) for i in range(n)})==n
            assert min(sum(bool(dot(m,g[i],q) or dot(m,g[(i+1)%n],q)) for i in range(n)) for m in product(range(q),repeat=3) if any(m))==n-1
            return g
    raise RuntimeError(f"no witness for q={q}, n={n}")
if __name__=='__main__':
    for q in (2,3,5):
        for n in range(3,q*q+q+2):
            print(q,n,witness(q,n))
