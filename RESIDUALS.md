# Final two catalogue checks

These are narrowed follow-ups to the [original register](QUESTIONS.md). The public shortlist counts one target per entry. Neither target has a verified general solution here.

## F11

Can a 34-plane partial spread in PG(7,2) have the specified 17 holes H and a member E in their six-dimensional vector span W such that H together with E contains six pairwise disjoint lines?

Use binary coordinates numbered by their integer values, with W represented by 0 through 63. The two-plane replacement in supplement §11, p. 57 recovers the hole set

    H = {4,5,6,7,9,10,11,17,18,19,25,26,27,32,40,48,56}.

For example, E = {1,2,3,36,37,38,39} allows lines {1,4,5}, {2,36,38}, {7,32,39}, {9,18,27}, {10,19,25} and {11,17,26}. Each triple sums to zero. Running [the local enumeration](scripts/check_f11.py) with Python 3 examines all 158 planes inside W avoiding H. The maximum is six for 152 choices and five for the other six.

The remaining test is exact. For at least one of those 152 choices, can 33 planes partition the 231 nonzero vectors outside H and E in the eight-dimensional ambient space? Any such partition gives the required spread by restoring E. Conversely deleting E gives that partition. A proof of impossibility must cover all 152 choices or justify a symmetry reduction.

[Kurz’s partition table, p. 26](https://epub.uni-bayreuth.de/id/eprint/6861/1/vsp.pdf#page=26) lists the type with 33 planes, six lines and six singletons. It does not prescribe H and E. [Divisible additive codes, Corollary 6.3](https://arxiv.org/abs/2611.41770) constrains the small pieces. The supplement’s 224-point search removes **two** planes. Its timeout gives no one-plane exclusion. The local computation here makes no claim about other hole types or planes outside W.

## F20

[Ram’s profile formula](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/subspace-profiles-over-finite-fields-and-qwhittaker-expansions-of-symmetric-functions/B1955D147D288C80945FDEC418A79639) already counts splitting subspaces for arbitrary operators using the rectangular profile. The separate question is whether [Bhatnagar–Prasad, Conjecture 5, equation (2.3)](https://arxiv.org/pdf/2605.01747#page=5) holds for every operator after replacing the leading factor by q^(d(d+1)/2), writing d for their m.

**Counterexample to the printed version.** Take multiplication by a root of the irreducible polynomial X³+X+1 over the binary field. Every nonzero vector generates the whole field under the first three powers of this operator. All seven lines split. The only invariant subspaces are zero and the whole space. The three flags contribute 2, 1 and 1/2, so the printed factor of 1 gives 7/2.

**Why the correction is forced.** For an irreducible operator of degree 3d, the only possible successive dimension jumps are permutations of (3d,0,0). Each occurs once with phase 1. Substitution into (2.3) gives the unscaled sum

    q^(d(3d−1)/2) (1 + q^(−d) + q^(−2d)).

[Chen–Tseng, Corollary 3.4](https://arxiv.org/abs/1208.0851) gives the splitting count

    q^(2d(d−1)) (q^(3d) − 1)/(q^d − 1)
      = q^(2d²) (1 + q^(−d) + q^(−2d)).

Dividing forces the proposed multiplier for any formula with this sum and a prefactor independent of the operator. Irreducible operators therefore settle necessity. Sufficiency for arbitrary operators, including several primary components, remains the target. The scalar specialization proved in Bhatnagar–Prasad gives zero for positive d and cannot distinguish multipliers.
