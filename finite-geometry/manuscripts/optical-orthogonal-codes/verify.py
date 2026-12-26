"""Check differences and correlation directly for five optical code witnesses."""
from itertools import permutations, product

CODES = {
    143: [[0,22,36,55,84], [0,8,11,49,58], [0,4,25,67,90], [0,6,13,37,52],
          [0,1,17,83,109], [0,2,12,56,125], [0,5,32,75,103]],
    144: [[0,16,21,35,41], [0,49,99,102,136], [0,7,9,33,69], [0,4,31,44,83],
          [0,1,30,86,97], [0,15,38,70,116], [0,10,22,73,90]],
    146: [[0,9,40,84,139], [0,23,27,33,143], [0,1,81,83,134], [0,17,89,94,118],
          [0,78,92,103,138], [0,42,61,76,98], [0,21,39,88,126]],
    162: [[0,2,16,109,129], [0,3,34,43,94], [0,4,5,29,92], [0,23,96,123,140],
          [0,32,78,90,108], [0,11,48,112,154], [0,41,79,126,136], [0,7,13,28,110]],
    167: [[0,29,132,134,150], [0,73,79,118,131], [0,59,155,156,163], [0,15,34,72,82],
          [0,44,87,137,164], [0,14,37,68,92], [0,5,26,66,91], [0,9,41,69,125]],
}

for v, rows in CODES.items():
    code = [frozenset(row) for row in rows]
    assert all(len(b) == 5 and all(0 <= x < v for x in b) for b in code)
    assert len(code) == len(set(code)) == (v-1)//20
    differences = [(x-y)%v for b in code for x,y in permutations(b, 2)]
    assert 0 not in differences and len(differences) == len(set(differences)) == 20*len(code)
    for i,j in product(range(len(code)), repeat=2):
        for d in range(v):
            if i != j or d != 0:
                assert len(code[i] & {(x+d)%v for x in code[j]}) <= 1, (v,i,j,d)
    print(f"v={v}: {len(code)} blocks, {len(differences)} differences; optimal by packing bound")
