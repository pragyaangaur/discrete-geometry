# Disjoint two-intersection sets

FG022 formalizes the incidence portion of Proposition 27.1. The finite-system hypotheses are exact line and point counts, the number of lines through each point and the unique line through distinct points, plus the source-reported two-intersection property. The bound q²(q−1), disjointness of long-secants, and equality complement size and line intersection sizes are kernel verified. The binary source witness is independently reconstructed via verify_binary_witness.py and checked in Lean in exponent coordinates. Actual general scattered-set incidence specialization, Baer-subplane identification and interpretation of bit-level operations as abstract field operations remain pending in Lean.

Lean: `FiniteGeometry.ScatteredPacking`, `FiniteGeometry.BinaryScattered`. Source: December 2026 research supplement, printed p. 135.

The general proof in FiniteGeometry.ScatteredMoments verifies the actual degree-four field-extension setting: coarsening injectivity, every scattered line intersection, the moment-based two-intersection theorem, the packing bound, and the intrinsic axioms of the forced Baer subplane, including secant closure and a quadrangle. Explicit coordinatization remains separate.
