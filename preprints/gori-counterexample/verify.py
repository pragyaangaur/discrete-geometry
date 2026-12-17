"""Nine cones and an order-independent bound, using only integer and rational arithmetic."""
from itertools import combinations, permutations
from fractions import Fraction
from math import prod

if not __debug__:
    raise RuntimeError("Enable assertions.")
points = [
    (0,0,0,0), (-9,-17,15,0), (-5,-66,15,0), (-7,-72,11,0),
    (-3,-89,-35,0), (-3,-89,-35,1), (6,-97,-14,1), (112,-97,-14,1)
]
faces = ['1236','1267','1345','1356','2347','2367','3456','3467','4567']

def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))

def det(rows):
    return sum((-1)**sum(a>b for a,b in combinations(p,2)) *
               prod(row[i] for row,i in zip(rows,p)) for p in permutations(range(4)))

def elem(x,k):
    return sum(map(prod,combinations(x,k)))

def run():
    edge = [diff(y,x) for x,y in zip(points,points[1:])]
    assert edge.pop(4)==(0,0,0,1) and all(x[-1]==0 for x in edge)
    lengths2 = [sum(a*a for a in x) for x in edge]
    assert lengths2==[595,2417,56,2421,586,11236]
    assert len(set(faces))==9
    lower=0
    for face in faces:
        a,b,c,d=map(int,face)
        assert 0<a<b<c<d<=7
        vals=[det([diff(points[i],points[a]) for i in (b,c,d,j)])
              for j in range(8) if j not in (a,b,c,d)]
        assert all(v*vals[0]>0 for v in vals)
        print(face,*vals)
        lower+=abs(vals[0])
    assert lower==807062
    w=[13,30,4,30,13,100]
    E,B=elem(w,3),sum(w)*elem(w,5)
    assert (E,B)==(341356,5554536000)
    cap=324225
    assert 2*cap>E and cap**2-E*cap+B==237525
    trace=sum(Fraction(x,y) for x,y in zip(lengths2,w))/3
    assert trace==Fraction(369011,2925)
    assert trace**3*cap<806900**2
    rate=Fraction(4131,100)
    b=rate/100
    for a in w[:5]:
        pivot=rate/a+b
        assert pivot>0
        print('pivot',pivot)
        b=b-(b*b+1)/pivot
    assert 190*rate**2*trace**3<806900**2
    rounded=[25,50,8,50,25,106]
    assert all(x<=y*y for x,y in zip(lengths2,rounded))
    residual=elem(rounded,4)
    assert residual==29827500
    gap=(lower-806900)*200000-residual
    assert gap==2572500
    print('Normalized lower bound',lower*200000)
    print('Normalized upper bound',806900*200000+residual)
    print('Gap after division by 24',Fraction(gap,24))

if __name__=='__main__':run()
