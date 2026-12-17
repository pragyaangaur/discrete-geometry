# Where the six-axis test stops

Paper 154 leaves [nine direct words](remaining.txt) and eight dependent averages. Number the lines from 1. Each of the nine fails the unrestricted test that B be positive semidefinite for every suffix and every parameter above the larger zero of H. Lines 1, 5 and 7 also fail the corresponding test for B + rA with the indicated paired-link bound.

Run `python3 obstructions.py` here with assertions enabled. It uses only the Python standard library. In the table ε = 1/1000. Indices of axes start at zero as in the paper.

| Line | Six suffix weights | λ | Additional paired link | Additional r |
| --- | --- | ---: | --- | ---: |
| 1 | 10,1,1,1,1,ε | 18 | 3,4 | 2+ε |
| 2 | ε,1,1,3,3,ε | 5 | | |
| 3 | ε,1,1,ε,3,3 | 5 | | |
| 4 | 1,1,ε,ε,3,3 | 5 | | |
| 5 | 10,ε,1,1,1,1 | 18 | 6,7 | 2+ε |
| 6 | 1,1,ε,3,3,ε | 5 | | |
| 7 | 10,ε,1,1,1,1 | 18 | 4,5 | 2+ε |
| 8 | 3,3,10,1,3,ε | 31 | | |
| 9 | 3,3,1,3,10,ε | 31 | | |

The checker multiplies weights by 1000 and λ by its square. This preserves signs by homogeneity. It checks H > 0 and 2mλ > s₃, placing λ above the larger root. It verifies Q > 0, reconstructs both alternating arrays and forms the matrix of B + rA multiplied by Q times the product of the weights. On the basis of differences with the last coordinate the determinant is strictly negative in all twelve tests. For the three additional tests the checker also confirms equality of the two links off the pair and identifies all omitted weights. Removing the sole suffix contributor gives the prefix mass bound in each case.

## Even retaining the prefix can fail

Consider line 9 with the two prefix weights retained. Let a be their sum and p their product. The complementary angles give

    λH + aZ = pH,     0 < 4p ≤ a².

For fixed suffix and λ, one could test the actual combination aA + B only over feasible a. Its rank-one subtraction has coefficient pH/Q. The full angle condition must still be checked because the cotangent identity alone loses the branch. One way to impose it is to take x as in Paper 154 and set the two prefix angles to θ and π − x − θ, both strictly between zero and π/2. The least possible a is 2√λ cot(x/2) by convexity of tangent, with equality at equal angles. Whenever A is positive semidefinite it therefore suffices to test this endpoint, subject to any stronger weight bounds.

There is already an obstruction on line 9 with feasible prefix weights. Take the suffix (10,106,59,43,43,7/1000), λ = 4380 and a = 6518/1000. Set p = λ + aZ/H. The final test verifies Z < 0 and 0 < 4p < a², so the two positive roots of t² − at + p are admissible. The suffix angle is in (π/2,π) by the root and sign checks. The prefix angle sum lies in (0,π) and has cotangent opposite to that of the suffix, so the total is exactly π. The checker finds a negative determinant for aA + B itself. This rules out the unrestricted combined test even with the exact angle equation. It does not impose every necessary condition for a maximizing violation.

## A different starting point

For line 9, keep the contracted two-form instead of bounding it by its Euclidean coefficient norm. For a normalized contraction G its squared comass is the largest squared singular value counted once per skew block. When its coefficient norm squared is at most two, a sufficient test is

    1 − |G|² + |G ∧ G|²/4 ≥ |G ∧ G ∧ G|²/36.

Indeed G has a kernel containing the contracting vector and hence at most three skew blocks in eight dimensions. The difference is the product of one minus each squared block value. If one value exceeds one, the other two are strictly below one under the norm bound, making the product negative. Start with the feasible witness above and measure the slack from the wedge terms before trying a uniform proof.

The examples separate the auxiliary inequalities from the desired comass bound. They do not exhibit violating planes or counterexamples to the eight-step comparison.
