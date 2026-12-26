# Eight singleton points in AG(3,4)

FG013 independently constructs an irreducible quartic line-and-singleton partition with exactly eight singleton points. The general 2q lower bound from FG012 proves optimality. The prescribed singleton set is the binary cube; the fourteen lines partition its complement. The source's reported three-direction formula has numerical value twelve at q=4; the new witness uses more directions. Priority review for the unrestricted optimum remains pending.

The Lean module defines GF(4) by explicit addition, multiplication, negation and inverse tables and verifies the field axioms. The principal theorem `FiniteGeometry.QuarticSingletons.eight_optimal` checks the actual affine partition and no-line and plane-crossing properties and proves minimality.

Run `python3 verify.py` to independently check all 64 points, 336 lines and 84 planes using the fixed witness. The optional `search.py` reproduces the exact-cover model with Z3. The verifier has no solver dependency.
