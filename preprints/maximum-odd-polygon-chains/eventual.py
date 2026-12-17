"""Exact eventual offsets of Paper 036 using only the Python standard library.

Run python3 eventual.py n k where k denotes an odd residue modulo 2n.
The answer concerns sufficiently large k in that residue class.
"""
from contextvars import ContextVar
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt
import sys


@lru_cache(None)
def cyclotomic(m):
    p = [-1]+[0]*(m-1)+[1]
    for j in range(1,m):
        if m%j:
            continue
        d = cyclotomic(j)
        q = []
        while len(p)>=len(d):
            start = len(p)-len(d)
            a = p.pop()
            q.append(a)
            for i,b in enumerate(d[:-1]):
                p[start+i] -= a*b
        assert not any(p)
        p = q[::-1]
    return tuple(p)


@lru_cache(None)
def pi_mid(bits):
    # Machin formula. Error below 2^(-bits-4) by alternating series.
    def atan_inv(x):
        total = Fraction()
        for i in range(bits+5):
            total += Fraction((-1)**i,(2*i+1)*x**(2*i+1))
        return total
    return 16*atan_inv(5)-4*atan_inv(239)


@lru_cache(None)
def cosine(n,j,bits):
    # Approximate 2^bits cos(pi*j/(2n)), with error at most two.
    j = min(j,4*n-j)
    scale = 1<<bits
    x = Fraction(round(scale*pi_mid(bits)*j/(2*n)),scale)
    term = total = Fraction(1)
    i = 0
    while True:
        i += 1
        term *= -x*x/((2*i-1)*(2*i))
        if i>=3 and abs(term)*scale <= Fraction(1,4):
            return round(scale*total)
        total += term


def real_sign(n,coeff):
    # Add the conjugate before reducing, giving twice the real part.
    coeff = [c+coeff[-j] for j,c in enumerate(coeff)]
    d = cyclotomic(4*n)
    while len(coeff)>=len(d):
        start = len(coeff)-len(d)
        a = coeff.pop()
        if a:
            for j,b in enumerate(d[:-1]):
                coeff[start+j] -= a*b
    norm = sum(map(abs,coeff))
    if not norm:
        return 0
    bits = 16
    while True:
        value = sum(c*cosine(n,j,bits) for j,c in enumerate(coeff) if c)
        if abs(value)>2*norm:
            return 1 if value>0 else -1
        bits *= 2


_sides = ContextVar("sides",default=None)

def finite_sign(n,k,terms):
    """Sign at t = pi/k. Bound rounding errors before testing exact equality."""
    if not terms:
        return 0
    coeff = {}
    for (a,b),c in terms.items():
        index,rem = divmod(a*k+b,n)
        if rem:
            raise ArithmeticError("angle outside the polygon mesh")
        index %= 4*k
        index = min(index,4*k-index)
        if index > k:
            index,c = 2*k-index,-c
        if index != k:
            coeff[index] = coeff.get(index,0)+c
    norm = sum(map(abs,coeff.values()))
    if not norm:
        return 0
    bits = 32
    while True:
        value = sum(c*cosine(k,j,bits) for j,c in coeff.items() if c)
        if abs(value)>2*norm:
            return 1 if value>0 else -1
        if bits==32:
            # An identity in exp(it/(2n)) is also a tie at the requested k.
            # Check each Laurent coefficient over Q(zeta_{4n}).
            rows = {}
            for (a,b),c in terms.items():
                for e,j in ((b,a),(-b,-a)):
                    rows.setdefault(e,[0]*(4*n))[j%(4*n)] += c
            poly = cyclotomic(4*n)
            def vanishes(row):
                while len(row)>=len(poly):
                    start = len(row)-len(poly)
                    c = row.pop()
                    if c:
                        for j,b in enumerate(poly[:-1]):
                            row[start+j] -= c*b
                return not any(row)
            if all(vanishes(row) for row in rows.values()):
                return 0
            # The extension degree is >= phi(k) >= sqrt(k) for odd k.
            # Only materialize an order-4k polynomial if the degree could fit.
            if k <= (max(rows)-min(rows))**2:
                exact = [0]*(4*k)
                for j,c in coeff.items():
                    exact[j] = c
                return real_sign(k,exact)
        bits *= 2


class Germ:
    """Sparse sums of cos(a*pi/(2n)+b*t/(2n)), for small positive t."""
    def __init__(self,n,terms=None):
        self.n = n
        self.terms = terms or {}
        self.cached = None

    def plus(self,other,sign=1):
        out = self.terms.copy()
        for key,c in other.terms.items():
            out[key] = out.get(key,0)+sign*c
            if not out[key]:
                del out[key]
        return Germ(self.n,out)

    def __add__(self,o):
        return self.plus(o)

    def __sub__(self,o):
        return self.plus(o,-1)

    def sign(self):
        if self.cached is not None:
            return self.cached
        n = self.n
        if _sides.get() is not None:
            self.cached = finite_sign(n,_sides.get(),self.terms)
            return self.cached
        bound = 2*max((abs(b) for a,b in self.terms),default=0)
        for j in range(bound+1):
            v = [0]*(4*n)
            for (a,b),c in self.terms.items():
                v[(a+j*n)%(4*n)] += c*b**j
            self.cached = real_sign(n,v)
            if self.cached:
                break
        return self.cached


def sine(n,a,b,c):
    return Germ(n,{((a-n)%(4*n),b):c})


def pair(n,i,j,x,y):
    # Each label is 2n times the offset. Scale G by 16 cos(t)^2.
    if j<n-1:
        shifts = [(0,8),(-4*n,4),(4*n,4)]
    elif n%2:
        shifts = [(-2*n,8),(2*n,8)]
    else:
        shifts = [(h*n,4) for h in (-3,-1,1,3)]
    v = Germ(n)
    for b,c in shifts:
        v += sine(n,2*(j-i),y-x+b,c)
    return v


def score(n,labels,p):
    v = Germ(n)
    if not n%2:
        v = sine(n,0,2*n,4*(-1)**p)-sine(n,0,4*n,2*(-1)**p)
    for j in range(1,n):
        for i in range(j):
            v += pair(n,i,j,labels[i],labels[j])
    return v


def grids(n,k,p,compact=True):
    rows = [[0]]
    for i in range(1,n):
        last = i==n-1
        half = int(last and not n%2)
        parity = p if last else i%2
        radius = 7 if last else 6
        c = i*k//n
        h = radius*(isqrt(n)+1)+2
        if compact:
            h = min(h,22)
        row = []
        for j in range(c-h,c+h+1):
            q = (2*j+half)*n-2*i*k
            if j%2==parity and q*q<=4*radius**2*n**3 and (not compact or abs(q)<40*n):
                row.append(q)
        rows.append(row)
    return rows


def cut(n,labels):
    zero = Germ(n)
    g = [{},{}]
    nodes = []
    for row in labels:
        nodes.append(list(range(len(g),len(g)+len(row)-1)))
        g.extend({} for _ in row[1:])
    unary = [zero]*len(g)

    def arc(x,y,c):
        g[x][y] = g[x].get(y,zero)+c
        g[y].setdefault(x,zero)

    for j in range(1,n):
        for i in range(j):
            t = [[pair(n,i,j,x,y) for y in labels[j]] for x in labels[i]]
            for a,x in enumerate(nodes[i]):
                unary[x] += t[a][0]-t[a+1][0]
                for b,y in enumerate(nodes[j]):
                    v = t[a][b]+t[a+1][b+1]-t[a][b+1]-t[a+1][b]
                    if v.sign()<0:
                        raise ArithmeticError("Monge inequality violated")
                    arc(x,y,v)
                    unary[x] -= v
            for b,y in enumerate(nodes[j]):
                unary[y] += t[0][b]-t[0][b+1]
    for x,c in enumerate(unary):
        if c.sign()>0:
            arc(x,1,c)
        if c.sign()<0:
            arc(0,x,zero-c)
    inf = Germ(n,{(0,0):1})
    for row in g:
        for c in row.values():
            inf += c
    for row in nodes:
        for x,y in zip(row[1:],row):
            arc(x,y,inf)

    # Shortest augmenting paths. Only addition, subtraction and order are used.
    while True:
        parent = {0:None}
        queue = deque([0])
        while queue and 1 not in parent:
            x = queue.popleft()
            for y,c in g[x].items():
                if y not in parent and c.sign()>0:
                    parent[y] = x
                    queue.append(y)
        if 1 not in parent:
            break
        y = 1
        path = []
        flow = None
        while y:
            x = parent[y]
            path.append((x,y))
            if flow is None or (g[x][y]-flow).sign()<0:
                flow = g[x][y]
            y = x
        for x,y in path:
            g[x][y] -= flow
            g[y][x] += flow
    # Optimal source sets are nested. The smallest one containing each
    # threshold, when it exists, therefore recovers every optimum.
    solutions = set()
    for x in range(len(g)):
        chosen = set(parent)
        chosen.add(x)
        todo = [x]
        while todo and 1 not in chosen:
            u = todo.pop()
            for v,c in g[u].items():
                if v not in chosen and c.sign()>0:
                    chosen.add(v)
                    todo.append(v)
        if 1 not in chosen:
            solutions.add(tuple(row[sum(y in chosen for y in nd)]
                                for row,nd in zip(labels,nodes)))
    return sorted(solutions)


def solve(n,k,check=False):
    if n<3 or k%2==0:
        raise ValueError("expected n >= 3 and odd k")
    k %= 2*n
    best = None
    for p in ([1] if n%2 else [0,1]):
        solutions = cut(n,grids(n,k,p))
        value = score(n,solutions[0],p)
        if check:
            matches = set()
            for other in product(*grids(n,k,p,False)):
                relation = (value-score(n,other,p)).sign()
                assert relation>=0
                if not relation:
                    matches.add(other)
            assert matches==set(solutions)
        if best is None or (value-best).sign()>0:
            best = value
            answers = set(solutions)
        elif not (value-best).sign():
            answers.update(solutions)
    lists = sorted(answers)
    assert len(lists)<=n+1
    assert all(all(0<=y-x<=4*n for x,y in zip(a,b))
               for a,b in zip(lists,lists[1:]))
    assert all(y-x<=4*n for x,y in zip(lists[0],lists[-1]))
    return [tuple(Fraction(x,2*n) for x in a) for a in lists]


def classes(answers):
    # Turn deviations in units of the angular mesh, up to reversal.
    keys = set()
    for a in answers:
        turns = tuple(y-x for x,y in zip(a[:-2],a[1:-1]))
        keys.add(min(turns,turns[::-1]))
    return sorted(keys)



def finite(n,k,check=False):
    """All exact optimal lists at the specified side count in Theorem 1."""
    if n<3 or k<=0 or k%2==0 or k*k<4096*n**3:
        raise ValueError("expected n >= 3 and odd k >= 64 n^(3/2)")
    token = _sides.set(k)
    try:
        return solve(n,k,check)
    finally:
        _sides.reset(token)


if __name__=='__main__':
    if sys.argv[1:2]==['--finite']:
        answers = finite(*map(int,sys.argv[2:]))
        for row in answers:
            print(*row)
        print(len(classes(answers)), "isometry classes")
    elif sys.argv[1:]==['--test']:
        if not __debug__:
            raise RuntimeError("Enable assertions")
        for n in (3,4):
            for k in range(1,2*n,2):
                ans = solve(n,k,True)
                print(n,k,len(ans),len(classes(ans)),flush=True)
        print("All optimal lists checked in seven residue classes")
    else:
        ans = solve(*map(int,sys.argv[1:]))
        print("All eventual maximizing offset lists, including the closing label")
        for a in ans:
            print(*a)
        print("Turn deviations up to reversal")
        for key in classes(ans):
            print(*key)
