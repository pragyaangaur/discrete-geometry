from itertools import permutations,product,combinations

def det(x,y,z):
    a,b,c=x
    d,e,f=y
    g,h,i=z
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)
u=[(a,i*b,j*c) for a,b,c in permutations((16,9,4)) for i,j in product((1,-1),repeat=2)]
assert len(u)==24 and all(sum(a*a for a in row)==353 for row in u)
assert all(sum(v[i]*v[j] for v in u)==2824*(i==j) for i,j in product(range(3),repeat=2))
D=sum(abs(det(*t)) for t in combinations(u,3))
assert D==5873456
print(D)
assert 31415**2*D**2*1629**3 > 10000**2*2824**3*24**3*1678**3
