# Binary extremal witness

The source construction of Contribution 27 is reproduced from scratch in the quotient by the binary polynomial x^12+x^6+x^4+x+1. Write ω for x. The verifier enumerates ω^0 through ω^4094 and confirms that they are exactly the nonzero residue vectors. Since ω^4095=1, every nonzero residue is a unit, proving the quotient is a field and ω primitive. Its unique multiplicative subgroups of orders 7, 15 and 63 are the nonzero elements of F8, F16 and F64.

For β=ω^585 the six vectors 1, β, β², ω, βω, β²ω have integer bit encodings 1, 937, 1198, 2, 1874, 2396. Their 64 binary sums are distinct. A nonzero vector with logarithm e determines the projective point e mod 273, since multiplication by F16* adds a multiple of 273 to the exponent. All 63 nonzero sums give distinct points. The source map φ(x)=ω^24 x^8 induces the point map e↦24+8e mod 273. The first four images are pairwise disjoint and the fourth iterate returns to the initial set. Their complement consists exactly of exponents congruent to 4 modulo 13, the projective points of ω^4 F64*. As F64∩F16=F4, this is the standard Baer subplane PG(2,4) transported by multiplication by ω^4.

The relative trace to F16 is T(x)=x+x^16+x^256. Its trace-zero kernel is a projective line: T(1)=1 ensures that it is a nonzero F16-linear map. In exponent coordinates its 17 points are

    39, 59, 78, 83, 89, 91, 118, 125, 156, 166, 178, 181, 182, 199, 227, 236, 250.

The verifier checks all 272 nonzero ordered differences of these points occur exactly once in Z/273Z. Hence all 273 translations are distinct lines, any pair of points lies in a unique translate, and this also checks the full cyclic incidence model. Each scattered set has 210 three-secants and 63 seven-secants. Their complement has 252 one-secants and 21 five-secants.

## Verification scope

The Python standard-library verifier checks the field's complete multiplicative cycle, all the binary vectors, projection, orbit, complement, complete trace line and all 273 line intersections.

Lean's FiniteGeometry.BinaryScattered checks explicit bit-level multiplication and power computations for the primitive order checks, basis, span/log certificate and trace-line entries, independence of the six generators, all four point-set cardinalities, disjointness, orbit period and exact complement coset. The abstract interpretation of the bit-level operations as field multiplication and the complete projective incidence specialization have not yet been formalized in Lean. The source construction is credited.
