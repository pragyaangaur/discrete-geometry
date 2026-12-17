"""Numerical illustration of Paper 036. Roundoff may break ties.
This is not an exact implementation of the algebraic minimum cuts.
"""
from collections import deque
from itertools import product
from math import cos, sin, tan, pi, isqrt
import sys


def cut(labels, costs):
    # Threshold nodes, source 0, sink 1.
    g = [{}, {}]
    nodes = []
    for row in labels:
        nodes.append(list(range(len(g), len(g)+len(row)-1)))
        g.extend({} for _ in row[1:])
    unary = [0.0]*len(g)

    def arc(x,y,c):
        g[x][y] = g[x].get(y,0.)+c
        g[y].setdefault(x,0.)

    for i,j,weight in costs:
        table = [[-weight*sin(y-x) for y in labels[j]] for x in labels[i]]
        for a,x in enumerate(nodes[i]):
            unary[x] += table[a+1][0]-table[a][0]
            for b,y in enumerate(nodes[j]):
                v = table[a][b+1]+table[a+1][b]-table[a][b]-table[a+1][b+1]
                assert v >= -1e-13
                arc(x,y,max(v,0.))
                unary[x] -= v
        for b,y in enumerate(nodes[j]):
            unary[y] += table[0][b+1]-table[0][b]
    for x,c in enumerate(unary):
        if c>0: arc(x,1,c)
        if c<0: arc(0,x,-c)
    inf = 1+sum(sum(row.values()) for row in g)
    for row in nodes:
        for x,y in zip(row[1:],row): arc(x,y,inf)

    while True:
        level = [-1]*len(g)
        level[0] = 0
        q = deque([0])
        while q:
            x = q.popleft()
            for y,c in g[x].items():
                if c>1e-14 and level[y]<0:
                    level[y] = level[x]+1
                    q.append(y)
        if level[1]<0: break
        adj = [list(row) for row in g]

        def send(x,cap):
            if x==1: return cap
            while adj[x]:
                y = adj[x][-1]
                if level[y]==level[x]+1 and g[x][y]>1e-14:
                    flow = send(y,min(cap,g[x][y]))
                    if flow:
                        g[x][y] -= flow
                        g[y][x] += flow
                        return flow
                adj[x].pop()
            return 0.
        while send(0,inf): pass
    return [values[sum(level[x]>=0 for x in row)] for values,row in zip(labels,nodes)]


def solve(n,k,check=False):
    if n<3 or k%2!=1 or k*k<4096*n**3:
        raise ValueError("Require n >= 3 and odd k >= 64 n^(3/2)")
    s,t = n-1,pi/k
    r,A = .5/cos(t),k*tan(t)/4
    delta = r*r*sin(t)*(1-cos(t))
    C = 2*r*cos(t/2)+(-1)**((k-1)//2)*delta
    best = None
    for parity in ([1] if n%2 else [0,1]):
        labels = [[0.]]
        for i in range(1,n):
            half = int(i==s and n%2==0)
            p = parity if i==s else i%2
            radius = 7 if i==s else 6
            a,h = i*k//n,radius*(isqrt(n)+1)+2
            labels.append([(j+half/2)*t for j in range(a-h,a+h+1)
                           if j%2==p and abs((2*j+half)*n-2*i*k)<40*n and ((2*j+half)*n-2*i*k)**2<=4*radius**2*n**3])
        b = 2*r if n%2 else 2*r*cos(t/2)
        sigma = 0 if n%2 else (-1)**parity
        costs = [(i,j,b if j==s else 1.) for j in range(1,n) for i in range(j)]

        def area(L):
            G = sum(w*sin(L[j]-L[i]) for i,j,w in costs)+sigma*delta
            return 1+(s*C+G)/(2*A)
        sol = cut(labels,costs)
        if check:
            assert abs(area(sol)-max(map(area,product(*labels)))) < 1e-10
        candidate = (area(sol),[round(x/t) for x in sol[:-1]])
        if best is None or candidate>best: best = candidate
    return best


if __name__=="__main__":
    if sys.argv[1:]==["--test"]:
        for n in range(3,6):
            for j in range(4):
                solve(n,2*isqrt(1024*n**3)+3+2*j,True)
        print("12 comparisons passed")
    else:
        area,steps = solve(*map(int,sys.argv[1:]))
        print("Approximate area in cells",area)
        print("One candidate in units of pi/k",steps)
