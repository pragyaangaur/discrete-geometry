from itertools import combinations, product
def det(x,y,z):
    a,b,c=x
    d,e,f=y
    g,h,i=z
    return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)
def check(q,extra):
    u=[list(map(int,line.split())) for line in open('a%d'%q)]
    assert len(u)==q and all(0<sum(x*x for x in v)<=10**10 for v in u)
    n=q+len(extra)
    w=[1+int(j in extra) for j in range(q)]
    s=[0]*4
    for t in combinations(range(q),3):
        v=abs(det(*(u[j] for j in t)))
        for mask in product((0,1),repeat=3):
            term=v
            for j,b in zip(t,mask):
                if not b:term*=w[j]
            s[sum(mask)]+=term
    gap=[x-10**10*(6141*y-20000*z) for x,y,z in zip(s,[n**3,3*q*n*n,3*q*q*n,q**3],[n,q,0,0])]
    print(q,n,gap)
    assert min(gap if q==11 else gap[:1])>0
for q in range(6,11):check(q,[])
for t in [[],[3],[0,3],[3,6,9],[0,3,6,9],[0,1,2,3,9],[0,1,2,3,8,9],[0,3,5,6,8,9,10],[0,2,3,4,5,6,8,9],[0,2,3,4,5,6,7,8,9],[0,2,3,4,5,6,7,8,9,10]]:check(11,t)
