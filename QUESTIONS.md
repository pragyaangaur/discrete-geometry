# Open problems and campaign results

[Current status audit](AUDIT.md) · The entries below preserve the original research questions and campaign assessments.

A question can be settled in a manuscript while its formal proof remains incomplete. This index records the state of this collection on 26 December 2026. It makes no claim of worldwide openness or priority. Independent mathematical review is pending. Search by ID or follow a numbered link to the PDF. See [proof scopes](PAPERS.md) and [declarations](lean/theorems.json).

[Finite geometry and codes](#finite-geometry-and-codes) · [Convex-hull working list](#convex-hull-working-list) · [Detailed subquestions](#detailed-subquestions) · [JSON](questions.json)

## Seven questions from the monograph

The numbers follow [Sascha Kurz, §II.11, printed page 123](https://arxiv.org/abs/2612.18485). Each row separates the original target from the work still needed.

| ID | Question | Evidence and remaining work |
|---|---|---|
| <a id="k01"></a>K01 | How many maximum-volume polycubes have n cells in dimension d ≥ 3 when n > d + 1? | Paper 008 gives a general tree count. An [exhaustive recount](preprints/perfect-polycubes/independent-counts/) agrees for d = 3, n ≤ 12 and d = 4, n ≤ 10. A [shape-by-shape check](preprints/perfect-polycubes/shapewise-check/) of the criterion finds no exception in the same range. The general proof still needs independent review. The d + 2 case has a principal Lean proof. [006](preprints/dplus2-polycubes/paper.pdf), [008](preprints/perfect-polycubes/paper.pdf) |
| <a id="k02"></a>K02 | Must every maximum-hull polyiamond be a canonical H figure or one extra triangle attached to H? | Review the finite cases 6–12 and the junction argument from 13 onward. Audit the counts separately. [019](preprints/polyiamond-bimonotonicity/paper.pdf), [020](preprints/polyiamond-apex-sharpness/paper.pdf), [021](preprints/polyiamond-leaf-penalty/paper.pdf), [022](preprints/polyiamond-paths-tripods/paper.pdf), [023](preprints/polyiamond-classification/paper.pdf), [024](preprints/polyiamond-junctions/paper.pdf), [025](preprints/polyiamond-row-changes/paper.pdf) |
| <a id="k03"></a>K03 | For regular k-gons outside the three regular tilings, what is the exact maximum hull area for n cells? | The odd leading term is formalized. Extend the odd exact formula beyond k ≥ 64 n^(3/2), or find its first failure. Check the computer-assisted even case. [003](preprints/odd-polygon-leading-term/paper.pdf), [032](preprints/hendecagons-and-exact-hulls/paper.pdf), [035](preprints/maximum-even-polygon-hulls/paper.pdf), [036](preprints/maximum-odd-polygon-chains/paper.pdf) |
| <a id="k04"></a>K04 | What is the maximum hull volume for connected segments or a rectifiable path in dimension at least three? | Separate prescribed lengths from fixed total length. Finish the 34 residual eight-segment pairs. Higher-dimensional examples exceed the convex-arc benchmark. [061](preprints/gori-counterexample/paper.pdf), [122](preprints/paths-beyond-convex-curves/paper.pdf), [147](preprints/final-array/paper.pdf), [154](preprints/six-suffix/paper.pdf) |
| <a id="k05"></a>K05 | Can one directly match marked lattice hexagons to quadratic-form classes to explain ω(D)r(D) = 6H(D)? | Review the arithmetic bijection and seek a geometric construction avoiding its existence theorem. [040](preprints/hexagons-and-binary-forms/paper.pdf) |
| <a id="k06"></a>K06 | What is the least hull area of n connected regular k-gons for k outside 3, 4 and 6? | Extend the octagon asymptotic and the exact results for multiples of twelve to exceptional sizes and other k. [032](preprints/hendecagons-and-exact-hulls/paper.pdf), [033](preprints/minimum-octagon-hulls/paper.pdf), [034](preprints/polygon-animals-and-disks/paper.pdf) |
| <a id="k07"></a>K07 | Which volumes occur among connected n-cell polycubes? | Audit the three-dimensional spectrum, including the low-excess exclusions. Determine the spectrum in higher dimensions. [009](preprints/polycube-top-band/paper.pdf), [010](preprints/polycube-volume-interval/paper.pdf), [011](preprints/polycube-spectrum-above-19/paper.pdf), [012](preprints/polycube-excess-ten-eleven/paper.pdf), [013](preprints/polycube-excess-thirteen/paper.pdf), [014](preprints/missing-polycube-volumes/paper.pdf), [015](preprints/polycube-layer-compression/paper.pdf), [016](preprints/polycube-templates/paper.pdf), [017](preprints/polycube-excess-nineteen/paper.pdf) |

## Finite geometry and codes

These entries cover all 42 active contributions in *Forty-Two Problems in Finite Geometry and Codes*, the 23 December 2026 research supplement prompted by Sascha Kurz and iteratively refined with ChatGPT Pro. The section numbers and printed start pages refer to that version. Contribution 30 was withdrawn. The index combines source questions, follow-ups and verification tasks. A missing independent check does not imply an unsolved theorem. See the [manuscripts](finite-geometry/MANUSCRIPTS.md) for the mathematical scope of each formalization.

### <a id="f01"></a>F01 · Ovoids with cyclic symmetry

Decide nonclassical cyclic ovoid existence for (q,d) = (128,3), (512,3 or 9), (1024,5 or 25), (2048,3), (4096,17). Study coupled secant planes and nonmonomial sections in odd degrees ≥9.

**Evidence** — No independent result recorded in this collection.

Supplement §01, p. 12

### <a id="f02"></a>F02 · Pseudo-hyperoval stabilizers

Audit the prime exclusions for pseudo-hyperoval automorphism groups. Reconstruct the structural restrictions independently.

**Evidence** — No independent result recorded in this collection.

Supplement §02, p. 16

### <a id="f03"></a>F03 · Cameron–Liebler line classes

In PG(3,7), decide the line-class parameters 21 and 24. Independently certify the exclusion at 18 and its complement.

**Evidence** — No independent result recorded in this collection.

Supplement §03, p. 20

### <a id="f04"></a>F04 · Special directions at sizes 26 and 39

Classify the extremal 26- and 39-point subsets of AG(2,13) up to affine equivalence, excluding unions of parallel lines. The minima are seven and six special directions respectively.

**Evidence** — FG040 exact minima 7 for 26 points and 6 for 39 points excluding unions of full parallel lines, fully kernel verified. Independent new 39-point construction and lower proofs; equivalence classifications pending.

Supplement §04, p. 23 · [FG040](finite-geometry/manuscripts/special-direction-minima/paper.pdf)

### <a id="f05"></a>F05 · Disjoint trace blocking sets

How many pairwise disjoint trace blocking sets fit in PG(2,q³)? Compare with nine sets of size 37 for q = 3. The general four-set construction is already known in the source.

**Evidence** — FG028 verifies nine disjoint sets for q = 3. The source proves existence of four for general q. Formalizing that construction is a separate task.

Supplement §05, p. 25 · [FG028](finite-geometry/manuscripts/cubic-trace-blocking-packing/paper.pdf)

### <a id="f06"></a>F06 · Multiple arc colorings

Determine when hyperoval colorings balance for powers of four. Test the proposed count for exponents divisible by three but not 27.

**Evidence** — No independent result recorded in this collection.

Supplement §06, p. 35

### <a id="f07"></a>F07 · Punctured parabola capsets

Determine the rank of the punctured-parabola caps and decide when a full Frobenius orbit is available in even extension degree. Prove a general rank formula for all m.

**Evidence** — FG023 full Theorem 07.1 and exact admissible coefficient count in Lean; small cap maxima and orbit rank pending.

Supplement §07, p. 43 · [FG023](finite-geometry/manuscripts/punctured-parabolas/paper.pdf)

### <a id="f08"></a>F08 · Binary affine avoiders

Classify binary [k,1]-avoiders at the second size 3r, r = 2^(n−k), then determine attainable sizes beyond the established interval below 4r.

**Evidence** — FG002: full Theorem 08.1; FG003: nested flat-difference constructions; FG026: independent general proof of the source-open complete low-cardinality spectrum below 4r, exactly 4r−2^j for 0≤j≤n−k+1; FG029: exact spanning hyperplane-avoider minimum n+2 for even n, n+3 for odd n; fully kernel-verified.

Supplement §08, p. 45 · [FG002](finite-geometry/manuscripts/affine-avoider-minimum/paper.pdf) · [FG003](finite-geometry/manuscripts/affine-avoider-differences/paper.pdf) · [FG026](finite-geometry/manuscripts/affine-low-spectrum/paper.pdf) · [FG029](finite-geometry/manuscripts/affine-spanning-minimum/paper.pdf)

### <a id="f09"></a>F09 · Irreducible affine partitions with singleton parts

For irreducible line-and-singleton partitions of AG(3,q), is the positive singleton bound 3q attained for primes above five? Determine the prime-power analogue and optimize directions.

**Evidence** — FG012: general moment obstruction, field-size singleton line and 2q lower bound; exact ternary minimum 6; FG013: exact quartic minimum 8; FG014: general prime-field bound 3q for q ≥ 5 in AG(3,q); FG015: exact quintic minimum 15; all in Lean; larger fields and direction optimization open.

Supplement §09, p. 49 · [FG012](finite-geometry/manuscripts/affine-singleton-moments/paper.pdf) · [FG013](finite-geometry/manuscripts/quartic-singleton-partition/paper.pdf) · [FG014](finite-geometry/manuscripts/prime-singleton-bound/paper.pdf) · [FG015](finite-geometry/manuscripts/quintic-singleton-partition/paper.pdf)

### <a id="f10"></a>F10 · Second-minimum subspace partitions

Enumerate second-minimum partition profiles and independently certify which exceptional types cannot occur.

**Evidence** — No independent result recorded in this collection.

Supplement §10, p. 50

### <a id="f11"></a>F11 · Line refinements and one-plane exchanges

Determine whether locally admissible one-plane exchanges of line refinements extend to global partitions.

**Evidence** — No independent result recorded in this collection.

[Current scope and evidence](RESIDUALS.md#f11)

Supplement §11, p. 57

### <a id="f12"></a>F12 · Transitive deficiency-one line parallelisms

Verify the reported transitive deficiency-one nonexistence theorem. Separate the unrestricted existence problem.

**Evidence** — The source reports nonexistence under the transitivity hypothesis. Independent verification pending.

Supplement §12, p. 59

### <a id="f13"></a>F13 · Singer-invariant line parallelisms

Decide point-cyclic line parallelism existence in PG(21,2) and PG(23,2). Audit the PG(11,2) orbit certificate separately.

**Evidence** — No independent result recorded in this collection.

Supplement §13, p. 62

### <a id="f14"></a>F14 · Divisible excess for subspace coverings

Resolve the residual rank-two, rank-four and even divisible-excess profiles. Remove the conditional hypotheses by classifying the degree-four points.

**Evidence** — No independent result recorded in this collection.

Supplement §14, p. 74

### <a id="f15"></a>F15 · Generalized saturation and bent-graph constructions

For non-MM bent maps with m=3 decide global chain existence, connectivity of good spaces and higher polar ranks. Test the sign conjecture in larger codimension. Aggregate Fourier orbits and decide realizability for b≥3. Evaluate general Fourier inversion efficiently.

**Evidence** — No independent result recorded in this collection.

Supplement §15, p. 94

### <a id="f16"></a>F16 · Grassmann resolving sets

Can 42 lines resolve the Grassmann graph on the lines of PG(6,2)? The 43-line witness is verified. Restricted replacement searches do not exclude other sets.

**Evidence** — FG008: 43-line resolving set fully formalized.

Supplement §16, p. 107 · [FG008](finite-geometry/manuscripts/grassmann-resolving/paper.pdf)

### <a id="f17"></a>F17 · The binary q-Kneser graph

Can the cross-intersection argument for binary subspaces yield the chromatic number of the q-Kneser graph on 4-spaces in dimension nine? First verify all quotient reductions in the smaller case.

**Evidence** — FG020: direct proof of cross-intersection bound 45 in PG(4,2), fully formalized; tau=3 chain enumeration and chromatic arithmetic independently verified in Python; full geometric reductions and chromatic theorem pending Lean.

Supplement §17, p. 108 · [FG020](finite-geometry/manuscripts/cross-intersecting-lines/paper.pdf)

### <a id="f18"></a>F18 · Regular q-graphs

Does a 4-regular q-graph in dimension seven exist over any field larger than F₂? The binary exclusion uses a separate RUP certificate.

**Evidence** — FG016: (7,2) over all finite fields in Lean; FG017: unrestricted binary (7,4) nonexistence by independent certified RUP refutation, mathematical reduction in Lean; FG018: dimension-five 2-regular nonexistence over all finite fields; FG019: general hyperplane count fully formalized; (7,4) over other fields remains open.

Supplement §18, p. 110 · [FG016](finite-geometry/manuscripts/regular-q-graphs-seven/paper.pdf) · [FG017](finite-geometry/manuscripts/binary-regular-q-graph-nonexistence/paper.pdf) · [FG018](finite-geometry/manuscripts/regular-q-graphs-five/paper.pdf) · [FG019](finite-geometry/manuscripts/hyperplane-neighbourhood-counts/paper.pdf)

### <a id="f19"></a>F19 · Quasi-optimal orbit codes

Investigate spans beyond twelve against known 2-Golomb ruler tables for exponent sets with difference multiplicity at most two. Establish which optima yield quasi-optimal orbit codes.

**Evidence** — FG009 exact normalized exponent minima for sizes 3–7 in Lean; known 8–12 independently enumerated; orbit-code implications pending.

Supplement §19, p. 112 · [FG009](finite-geometry/manuscripts/exponent-sets/paper.pdf)

### <a id="f20"></a>F20 · Splitting subspaces

Count splitting subspaces for multiple primary components and d≥3. Prove or correct the proposed prefactor q^(d(d+1)/2) in the three-block formula.

**Evidence** — No independent result recorded in this collection.

[Current scope and evidence](RESIDUALS.md#f20)

Supplement §20, p. 113

### <a id="f21"></a>F21 · Universal cycles

Extend universal subspace cycles beyond four-vector windows in dimensions six and seven. Check the two certificates independently.

**Evidence** — No independent result recorded in this collection.

Supplement §21, p. 116

### <a id="f22"></a>F22 · Binary subspace middle levels

Construct middle-level Hamilton cycles for k≥5 or larger fields. Verify the quotient lifts for the known binary cases.

**Evidence** — No independent result recorded in this collection.

Supplement §22, p. 117

### <a id="f23"></a>F23 · Binary flag Gray cycles

Check Hamilton connectivity for the specified chamber adjacency and clarify the step metric before posing a stronger Gray-cycle question.

**Evidence** — The source reports Hamilton connectivity for standard flag distances. Independent verification pending.

Supplement §23, p. 120

### <a id="f24"></a>F24 · Regulus completions

Count completions up to projective equivalence, beyond labeled counting, and determine dependence on the cross-ratio of the prescribed ruling lines.

**Evidence** — FG033–035 exact rq+q+2 minimum and full labeled minimum enumeration for 3≤r≤q: q(q²−1) if r<q and q(q²−1)+choose(q+1,2) if r=q, fully kernel verified.

Supplement §24, p. 124 · [FG033](finite-geometry/manuscripts/regulus-completion/paper.pdf) · [FG034](finite-geometry/manuscripts/regulus-optimal/paper.pdf) · [FG035](finite-geometry/manuscripts/regulus-last-line/paper.pdf)

### <a id="f25"></a>F25 · Shortest minimal codes

Is the shortest four-dimensional minimal linear code over F₇ of length 29 or 30? The prescribed-regulus calculations alone do not decide this. Decide whether the additive minimum m(11,2,2) is 12 or 13.

**Evidence** — FG033: restricted lower bound 4q+2 for sets containing three complete skew ruling lines, matches source construction; FG034 actual sufficiency gives the exact restricted minimum; global minimum remains open in our verification.

Supplement §25, p. 125 · [FG033](finite-geometry/manuscripts/regulus-completion/paper.pdf) · [FG034](finite-geometry/manuscripts/regulus-optimal/paper.pdf) · [FG035](finite-geometry/manuscripts/regulus-last-line/paper.pdf)

### <a id="f26"></a>F26 · Rank-two saturation

Determine the minimum dimension of rank-two saturating subspaces in three coordinates for extension degrees adjacent to five. At degree five the answer is five.

**Evidence** — FG036–037 exact minimum five for every degree-five finite extension, fully kernel verified including both lower-bound cases.

Supplement §26, p. 133 · [FG036](finite-geometry/manuscripts/saturation-five/paper.pdf) · [FG037](finite-geometry/manuscripts/saturation-exact/paper.pdf)

### <a id="f27"></a>F27 · Disjoint scattered linear sets

Can q²(q−1) pairwise disjoint rank-six scattered sets be packed in PG(2,q⁴) for q ≥ 8? Equality forces a Baer-subplane complement. Test the rank-83 conjecture for triples and classify equality cases. Determine whether subspaces in F_(q^12) suffice.

**Evidence** — FG022: incidence packing bound and equality complement counts in Lean; general scattered two-intersection theorem, packing and equality Baer-subplane incidence axioms kernel verified; binary orbit independently reproduced; abstract binary field-model interpretation and larger witnesses pending.

Supplement §27, p. 135 · [FG022](finite-geometry/manuscripts/scattered-packing/paper.pdf)

### <a id="f28"></a>F28 · Non-extendable MRD codes

Characterize short non-extendable MRD codes under the original constraints. Check when the maximal scattered construction is unique.

**Evidence** — No independent result recorded in this collection.

Supplement §28, p. 140

### <a id="f29"></a>F29 · Rank-metric isometries

What are the smallest ambient matrix dimensions admitting a genuine two-sided rank-metric extension failure? Distinguish this from the sharp q threshold for left extension.

**Evidence** — FG024: normalized kernel-preserving rank-one-generated extension when generator count ≤ q or column-span dimension < q; FG025: independent negative answer to Gorla–Salizzoni Question 2.10 over every q > 2 using (q+2)-square codes, fully kernel-verified both extension forms and structural condition; FG027: FG024 kernel-only bounds sharp at q+1 generators and column dimension q, every q>2, in Lean; FG031: under both kernel and image preservation, column-span dimension ≤q suffices for invertible left extension, fully kernel-verified; FG038 sharp obstruction at q+1 for invertible left composition under both conditions, with right extension proved; thus uniform left threshold exactly q. Minimum arbitrary two-sided counterexample dimension and priority review pending.

Supplement §29, p. 141 · [FG024](finite-geometry/manuscripts/rank-metric-extension/paper.pdf) · [FG025](finite-geometry/manuscripts/rank-metric-counterexample/paper.pdf) · [FG027](finite-geometry/manuscripts/rank-metric-sharpness/paper.pdf) · [FG031](finite-geometry/manuscripts/rank-metric-boundary/paper.pdf) · [FG038](finite-geometry/manuscripts/rank-metric-exact-boundary/paper.pdf)

### <a id="f31"></a>F31 · Perfect radius-one sum-rank codes

Classify binary 2×2 radius-one perfect sum-rank codes at feasible lengths (2^(6m)−1)/9 up to equivalence. Which are connected by switching? Determine the whole five-switch component.

**Evidence** — FG039 exact positive lengths (2^(6m)−1)/9 with nonlinear necessity, linear dimension 4t−6m and nonprojective syndrome partitions for every m≥1, fully kernel verified. Global equivalence/switch classification pending.

Supplement §31, p. 144 · [FG039](finite-geometry/manuscripts/perfect-sum-rank/paper.pdf)

### <a id="f32"></a>F32 · Optimal optical orthogonal codes

For weight-five optical orthogonal codes, when does doubling an optimal length preserve optimality? Test the difference conditions against the five verified lengths.

**Evidence** — FG004: general bound and five exact optima formalized.

Supplement §32, p. 150 · [FG004](finite-geometry/manuscripts/optical-orthogonal-codes/paper.pdf)

### <a id="f33"></a>F33 · Chebyshev permutation arrays

Classify optimal 35-word Chebyshev-distance-four arrays on seven letters under noncyclic symmetry groups.

**Evidence** — FG005: exact cyclic optimum 35 fully formalized.

Supplement §33, p. 154 · [FG005](finite-geometry/manuscripts/chebyshev-permutation-codes/paper.pdf)

### <a id="f34"></a>F34 · Kendall-distance permutation codes

Can 14 permutations of seven symbols have minimum Kendall distance ten? The distance-eleven optimum eight uses two independent finite searches.

**Evidence** — FG032: exact P(7,11)=8 by two complete independent normalized searches; 8-word witness and soundness reductions in Lean; upper enumeration computational.

Supplement §34, p. 155 · [FG032](finite-geometry/manuscripts/kendall-eleven/paper.pdf)

### <a id="f35"></a>F35 · Symbol-pair and b-symbol codes

Determine the shortest linear b-symbol lengths for b = k−1 and k ≥ 4, and for b = 2, k ≥ 4 over nonbinary fields. Compare the dimension-three proofs for q = 2,3,5.

**Evidence** — FG021: general cyclic Plotkin averaging bound and q³ symbol-pair length lower bound fully formalized; all 45 short-length witnesses, exact joining, and full exact length formula for q=2,3,5 and every d ≥ 2 verified; general prime-power attainment pending.

Supplement §35, p. 158 · [FG021](finite-geometry/manuscripts/window-plotkin/paper.pdf)

### <a id="f36"></a>F36 · Single-track Gray codes

For 18 single-track heads without equal spacing, can any period exceed 262044 up to the upper bound 262116?

**Evidence** — No independent result recorded in this collection.

Supplement §36, p. 160

### <a id="f37"></a>F37 · Universal partial tori

Independently reproduce the universal partial torus constructions and provide proof logs for the infeasible parameter sets.

**Evidence** — No independent result recorded in this collection.

Supplement §37, p. 161

### <a id="f38"></a>F38 · Binary single-insertion covering codes

Is there a binary length-eight single-insertion cover smaller than the verified 70-word construction? Give a smaller code or an exclusion through 69.

**Evidence** — FG010 verifies the minima through length five and upper witnesses through eight. A separate search excludes size 19 at length six. Kernel replay of that exclusion remains pending.

Supplement §38, p. 167 · [FG010](finite-geometry/manuscripts/insertion-covering/paper.pdf)

### <a id="f39"></a>F39 · Cyclic insertion covers

Determine exact cyclic insertion-cover sizes beyond the small binary and ternary cases. Can one construct sequences with better asymptotic constants?

**Evidence** — FG011: exact binary n=3,4 in Lean; all five small optima independently reproduced, all witnesses kernel-checked; larger lengths open.

Supplement §39, p. 168 · [FG011](finite-geometry/manuscripts/cyclic-insertion-covers/paper.pdf)

### <a id="f40"></a>F40 · Binary asymmetric covering

Close the binary asymmetric covering intervals at lengths 7, 8 and 9. Exact minima are now established at lengths 7 (D(7,2)=14, Lean kernel) and 8 (D(8,2)=23, hybrid Lean + pure-RUP LRAT); determine the exact value at length 9 (now in 36--40).

**Evidence** — FG030: fully formalized general rank and puncture bounds, exact n=3–6, unconditional lower 13/20/33 and independent witnesses 14/23/40 at n=7–9. The length-seven follow-up closes D(7,2)=14 in Lean, strengthens the unconditional bounds to 22–23 at n=8 and 35–40 at n=9, and proves D(8,2)≥23 implies D(9,2)≥36. The length-eight hybrid follow-up establishes D(8,2)=23 (Lean 4.36.0 reduction + pure-RUP LRAT, HAS_RAT=0, not replayed in Lean) and lifts D(9,2)≥36 via lower9_from8. Exact n=9 remains open.

Supplement §40, p. 173 · [FG030](finite-geometry/manuscripts/asymmetric-cover-profiles/paper.pdf) · [Length-seven follow-up](finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/paper.pdf) · [Length-eight follow-up](finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight/paper.pdf)

### <a id="f41"></a>F41 · Uniformity of covering arrays

Reproduce the reported classification of strength-five binary covering arrays with 52 rows and eight columns by the number of nonuniform columns. The verified example has four. Reproduce the reported eight classes before treating this as a new classification.

**Evidence** — FG007: unbalanced 52-row array fully formalized.

Supplement §41, p. 175 · [FG007](finite-geometry/manuscripts/covering-array-nonuniform/paper.pdf)

### <a id="f42"></a>F42 · Identifying codes

Determine minimum identifying-code sizes in the three-coordinate Hamming graph for alphabet sizes 4 through 7. Upper bounds 34 and 47 for 6 and 7 are witnesses only.

**Evidence** — FG001: q=5,6 witnesses formalized; FG006: independent q=7 bounds 48 and 47 and q=6 bound 34 found and fully formalized.

Supplement §42, p. 176 · [FG001](finite-geometry/manuscripts/identifying-codes/paper.pdf) · [FG006](finite-geometry/manuscripts/identifying-code-seven/paper.pdf)

### <a id="f43"></a>F43 · Constant weight codes

Determine A(32,12,15). Can a constant-weight binary code of length 32, weight 15 and distance at least 12 have at least 647 words? Verify the 646 witness.

**Evidence** — No independent result recorded in this collection.

Supplement §43, p. 178

## Convex-hull working list

These 40 tasks include variants, prior results and finite checks. The identifiers follow the original working list. The last column links related papers where the campaign recorded a mapping. A dash indicates no direct mapping. For the current scope of a paper use its own statement and the catalogue above.

| ID | Target | Campaign record | Papers |
|---|---|---|---|
| <a id="h01"></a>H01 | d = 3 polycubes with m = 10 | written classification and arithmetic necessity for m = 10, pending review | [012](preprints/polycube-excess-ten-eleven/paper.pdf) |
| <a id="h02"></a>H02 | d = 3, m = 11 and m = 13 necessity | written necessity for m = 11 and m = 13, pending review | [012](preprints/polycube-excess-ten-eleven/paper.pdf), [013](preprints/polycube-excess-thirteen/paper.pdf) |
| <a id="h03"></a>H03 | d = 3, m = 6 iff n ≥ 4 and m = 9 iff n ≥ 5 | proved by hand | — |
| <a id="h04"></a>H04 | d = 3, which m occur for 14 ≤ n ≤ 143 | computer-assisted spectrum for all n ≥ 12, pending independent review | [011](preprints/polycube-spectrum-above-19/paper.pdf), [014](preprints/missing-polycube-volumes/paper.pdf), [015](preprints/polycube-layer-compression/paper.pdf), [016](preprints/polycube-templates/paper.pdf), [017](preprints/polycube-excess-nineteen/paper.pdf) |
| <a id="h05"></a>H05 | Polyiamonds, Conjecture A leftover cases | written proof of Conjecture A for every size, pending independent review | [019](preprints/polyiamond-bimonotonicity/paper.pdf) |
| <a id="h06"></a>H06 | Polyiamonds, certify the finite cases | uniform row identities and exact finite checks in Paper 025, pending review | [025](preprints/polyiamond-row-changes/paper.pdf) |
| <a id="h07"></a>H07 | Maximal d-polycubes with d + 2 cells | proved by hand | [006](preprints/dplus2-polycubes/paper.pdf) |
| <a id="h08"></a>H08 | Polyplets (squares joined at edges or corners) | proved by hand (the maximum hull area is n + ⌊n²/4⌋ for every n ≥ 1, through X + Y ≤ N + max(c, e) for a king spanning tree) | [001](preprints/polyplet-maximum/paper.pdf) |
| <a id="h09"></a>H09 | Counting convex polyiamonds | Previously tabulated in OEIS A096004. | — |
| <a id="h10"></a>H10 | Which hull areas occur for polyiamonds and polyhexes | 10a proved. Paper 018 refutes 10b at 85 cells and gives a corrected computer-assisted classification for all n, pending review. | [005](preprints/polyhex-spectrum-gap/paper.pdf), [007](preprints/polyiamond-area-spectrum/paper.pdf), [018](preprints/polyhex-area-spectrum/paper.pdf) |
| <a id="h11"></a>H11 | Reflex-corner bounds for square-cell unions | proved by hand (coefficient 1/2 for connected complement; coefficient 1/4 without topology hypotheses) | [002](preprints/reflex-corner-bound/paper.pdf) |
| <a id="h12"></a>H12 | n = d + 1 segments, uniqueness of the maximising star | refuted (every d ≥ 2 and every choice of lengths; Gori's upper bound, Step 0 and the sign normalisation are now proved as well, so nothing is assumed) | — |
| <a id="h13"></a>H13 | Bijective proof of ω(D) r(D) = 6H(D) | Written arithmetic bijection in Paper 040, pending review. Uses Dickson for existence and quaternion arithmetic for the maps. | [040](preprints/hexagons-and-binary-forms/paper.pdf) |
| <a id="h14"></a>H14 | Polyiamond Claim C in full | written proof for n≥13 in Paper 024 and finite verification for 6–12 in Paper 023, pending review | [022](preprints/polyiamond-paths-tripods/paper.pdf), [023](preprints/polyiamond-classification/paper.pdf), [024](preprints/polyiamond-junctions/paper.pdf) |
| <a id="h15"></a>H15 | Odd regular polygons, leading coefficient | proved in the coordinate model | [003](preprints/odd-polygon-leading-term/paper.pdf) |
| <a id="h16"></a>H16 | Even k, stability of optimisers | refuted as a universal half-polygon limit-shape claim by the three-arm hexagonal family; the necessary equidistribution condition remains valid | [004](preprints/even-polygon-limit-shapes/paper.pdf) |
| <a id="h17"></a>H17 | d = 3, the band U(n) < m < M(n) − ρ(n) | written proof for n ≥ 1280 and interval certificate for 144 ≤ n < 1280, pending review. Smaller sizes remain separate. | [009](preprints/polycube-top-band/paper.pdf), [010](preprints/polycube-volume-interval/paper.pdf), [011](preprints/polycube-spectrum-above-19/paper.pdf) |
| <a id="h18"></a>H18 | Corrected structural statement after the 8-cube counterexample | Review the replacement structural claim. The original universal layer assertion fails. | — |
| <a id="h19"></a>H19 | Perfect polycubes and enumeration | written proof for arbitrary multiplicities by monotone paths and an acyclic dependency graph. The former pair and triple test fails for a four-cycle. | [008](preprints/perfect-polycubes/paper.pdf) |
| <a id="h20"></a>H20 | Gori’s Conjecture 1.9, Zalgaller, Tilli | Several special cases and counterexamples. See K04 for remaining comparisons. | [026](preprints/connected-segments-corank-two/paper.pdf), [027](preprints/six-segments-in-space/paper.pdf), [028](preprints/seven-segments-and-convex-arcs/paper.pdf), [029](preprints/convex-arcs-all-dimensions/paper.pdf), [030](preprints/seven-segments-dimension-four/paper.pdf), [031](preprints/eight-segments-in-space/paper.pdf), [037](preprints/six-segments-one-unrestricted/paper.pdf), [038](preprints/six-segments-two-and-four/paper.pdf) |
| <a id="h21"></a>H21 | Regular polygon extrema and enumeration | Paper 032 certifies the finite table and census. Papers 033 and 034 give the octagon asymptotic and exact minima and minimizers for 12 dividing k at nonexceptional sizes, pending review. Paper 035 gives all even maxima and optimizers by a computer-assisted proof pending review. Paper 036 gives exact odd maxima for k ≥ 64 n^(3/2), pending review. Paper 041 gives the minimum leading term for every even k ≥ 8, including paths with no extra contacts, pending review. Paper 042 gives an exact maximum and optimizer description for each fixed odd k and all sufficiently large n, pending review. Paper 051 gives a threshold n ≥ (100k)^120 + 1, at most four cuts for the maximum, eventual affine counts modulo 4k and an explicit eventual pentagon table, pending review. Paper 045 gives the order of the minimum excess over the bulk disk term for odd k, pending review. Paper 046 identifies the second-order coefficient for odd multiples of three, pending review. Paper 047 identifies the first-order coefficient for k ≡ 5 mod 6, pending review. Paper 048 identifies the first-order coefficient for k ≡ 1 mod 6, pending review. Paper 052 gives the exact minimum leading term for sufficiently large odd multiples of three and the square-root error order with incidental contacts, pending review. Paper 053 gives the exact minimum leading term for sufficiently large k ≡ 1 mod 6, pending review. Paper 054 gives the exact minimum leading term for sufficiently large k ≡ 5 mod 6, pending review. A uniform all-size answer for odd k and general D2 remain open. For every fixed sufficiently large odd k the ordinary minimum has a Θₖ(√n) remainder, pending review. For even k ≥ 8 with k/2 divisible by three or having two distinct prime factors, Paper 041 gives a Θₖ(√n) ordinary remainder, pending review. Paper 054 also improves the strict path remainder for all sufficiently large odd k, pending review. For n ≥ 3 and odd k ≥ 64 n^(3/2), Paper 036 gives a unique maximizer up to isometry when n is odd or 2φ(g) > g for g = gcd(n,k). This includes all g with at most two distinct prime factors. In this many-sided range the general network has O(n) vertices, and the optimal lists stabilize on each odd residue class by k ≥ 2^(400n²). The intermediate range of D1 remains open. Independent review is pending. | [032](preprints/hendecagons-and-exact-hulls/paper.pdf), [033](preprints/minimum-octagon-hulls/paper.pdf), [034](preprints/polygon-animals-and-disks/paper.pdf), [035](preprints/maximum-even-polygon-hulls/paper.pdf), [036](preprints/maximum-odd-polygon-chains/paper.pdf), [041](preprints/minimum-even-polygon-hulls/paper.pdf), [042](preprints/large-odd-polygon-animals/paper.pdf), [045](preprints/minimum-odd-polygon-hulls/paper.pdf) |
| <a id="h22"></a>H22 | Square-cell bound of Bezdek, Braß and Harborth | proved (published) | — |
| <a id="h23"></a>H23 | Polyiamond maximum ⌊(n² + 10n + 4)/12⌋ | proved by Kurz (Part II, unrefereed); now checked in Lean | — |
| <a id="h24"></a>H24 | Lemma V, the tree lemma | proved by Kurz | — |
| <a id="h25"></a>H25 | Polyhex perimeter bound and Theorem A of II.10 | proved by Kurz; now checked in Lean | — |
| <a id="h26"></a>H26 | Planar areas theorem (Theorem 3 of Part I) | proved by Kurz; now checked in Lean | — |
| <a id="h27"></a>H27 | The 8-cube counterexample to Conjecture 1 | proved by Kurz; now checked in Lean | — |
| <a id="h28"></a>H28 | Lemma B and Proposition C in d dimensions | proved by Kurz; now checked in Lean | — |
| <a id="h29"></a>H29 | d = 3 small-values theorems m = 3, 5, 7, 8 | proved by Kurz | — |
| <a id="h30"></a>H30 | Class number identity in general | Proved by Kurz. Paper 040 gives a bijection for the admissible residues of II.11(5), pending review. | [040](preprints/hexagons-and-binary-forms/paper.pdf) |
| <a id="h31"></a>H31 | Polyhex Lemma 10.1 identity | proved by Kurz | — |
| <a id="h32"></a>H32 | Case (b) family of polyhex minimisers | proved by Kurz | — |
| <a id="h33"></a>H33 | Steffanová's polyiamond bound fails exactly when n ≡ 4 (mod 6) | proved by Kurz | — |
| <a id="h34"></a>H34 | Generating function of Conclusion 3.2 | proved by Kurz | — |
| <a id="h35"></a>H35 | Proposition P1 arithmetic for the polyiamond potential | proved by Kurz | — |
| <a id="h36"></a>H36 | Maximisers for n ≤ d + 1 counted by trees | proved by Kurz; now checked in Lean | — |
| <a id="h37"></a>H37 | Minimum polycube hull is n, attained exactly by boxes | proved by Kurz | — |
| <a id="h38"></a>H38 | Class number identity and G(D) = 1 list for D ≤ 427 | proved (finite range) | — |
| <a id="h39"></a>H39 | Polyhex minimiser counts for n ≤ 40 | verified by computer; Theorem C arithmetic proved | — |
| <a id="h40"></a>H40 | Exhaustive maxima for small n | proved (for every n in all three tilings) | — |

## Detailed subquestions

These 26 entries break the monograph questions into smaller claims and verification tasks. They overlap the working list. For three-dimensional polycubes with n cells write m = 6 vol(conv P) − 6n. H refers to the canonical polyiamond family in §II.8. The final five tasks concern reproducibility or formalization.

| ID | Target | Source | Where to start |
|---|---|---|---|
| <a id="ch-a1"></a>CH-A1 | Characterize perfect polycubes combinatorially. | §II.5 | [008](preprints/perfect-polycubes/paper.pdf) |
| <a id="ch-a2"></a>CH-A2 | Count maximizers up to lattice symmetries beyond d+2 cells. | §II.5 | [006](preprints/dplus2-polycubes/paper.pdf), [008](preprints/perfect-polycubes/paper.pdf) |
| <a id="ch-b1"></a>CH-B1 | For n≥5 prove necessity of n+2=abc, a,b,c≥2, for m=10. | §II.6 | [012](preprints/polycube-excess-ten-eleven/paper.pdf) |
| <a id="ch-b2"></a>CH-B2 | For n≥5 prove every m=10 figure is a box with two cells removed. | §II.6 | [012](preprints/polycube-excess-ten-eleven/paper.pdf) |
| <a id="ch-b3"></a>CH-B3 | For m = 11 and n ≥ 7, must one of the factorization or congruence conditions of Paper 012 hold? | §II.6 | [012](preprints/polycube-excess-ten-eleven/paper.pdf) |
| <a id="ch-b4"></a>CH-B4 | For n≥7 prove m=13 occurs only if n≡0 mod 4 or n≡1 mod 6. | §II.6 | [013](preprints/polycube-excess-thirteen/paper.pdf) |
| <a id="ch-b5"></a>CH-B5 | Determine the general rule for m = 14. | §II.6 | [015](preprints/polycube-layer-compression/paper.pdf) |
| <a id="ch-b6"></a>CH-B6 | Resolve the remaining small excesses for 14≤n≤143. | §II.6 | [016](preprints/polycube-templates/paper.pdf), [017](preprints/polycube-excess-nineteen/paper.pdf) |
| <a id="ch-b7"></a>CH-B7 | Determine whether every integer excess in the near-maximum band of Conjecture 3 occurs, with the correct threshold in n. | §II.6 | [009](preprints/polycube-top-band/paper.pdf), [010](preprints/polycube-volume-interval/paper.pdf), [011](preprints/polycube-spectrum-above-19/paper.pdf), [014](preprints/missing-polycube-volumes/paper.pdf) |
| <a id="ch-c1"></a>CH-C1 | Claim C. Every extremal polyiamond with n≥6 is congruent to H with a row of at least four cells, or to H plus one cell. | §II.8 | [023](preprints/polyiamond-classification/paper.pdf), [024](preprints/polyiamond-junctions/paper.pdf) |
| <a id="ch-c2"></a>CH-C2 | Conjecture A on the two vanishing defects for extremal polyiamonds. | §II.8 | [019](preprints/polyiamond-bimonotonicity/paper.pdf) |
| <a id="ch-c3"></a>CH-C3 | Conjecture C′. For a bimonotone equality pair with at most four leaves, n≥13, outside H and H+cell, prove F(n)−Ψ≥2. | §II.8 | [022](preprints/polyiamond-paths-tripods/paper.pdf), [023](preprints/polyiamond-classification/paper.pdf) |
| <a id="ch-c4"></a>CH-C4 | Establish apex sharpness for lonely leaves. | §II.8 | [020](preprints/polyiamond-apex-sharpness/paper.pdf) |
| <a id="ch-c5"></a>CH-C5 | Prove or refute Ψ(S,T) − area(conv S) ≥ ν(T) − 6 for tree polyiamonds. | §II.8 | [021](preprints/polyiamond-leaf-penalty/paper.pdf) |
| <a id="ch-c6"></a>CH-C6 | Establish the observed junction and segment structure (S1),(S2) for extremal figures n≥13. | §II.8 | [024](preprints/polyiamond-junctions/paper.pdf), [025](preprints/polyiamond-row-changes/paper.pdf) |
| <a id="ch-d1"></a>CH-D1 | Determine exact M_k(n), and maximizers, for k≥5, k≠6. | §II.9–10 | [003](preprints/odd-polygon-leading-term/paper.pdf), [035](preprints/maximum-even-polygon-hulls/paper.pdf), [036](preprints/maximum-odd-polygon-chains/paper.pdf), [078](preprints/all-size-polygon-hulls/paper.pdf) |
| <a id="ch-d2"></a>CH-D2 | Determine the minimum hull area and minimizers for regular k-gon animals, k≥5, k≠6. | §II.9–10 | [033](preprints/minimum-octagon-hulls/paper.pdf), [034](preprints/polygon-animals-and-disks/paper.pdf), [083](preprints/minimum-hulls-by-strips/paper.pdf) |
| <a id="ch-e1"></a>CH-E1 | Gori Conjecture 1.9 for d≥3, n≥d+3. Can an optimizer for arbitrary positive lengths be chosen as an injective nonnegative convex polygonal curve? See Paper 061 for a counterexample to the unrestricted assertion. | §II.4 | [061](preprints/gori-counterexample/paper.pdf), [147](preprints/final-array/paper.pdf), [154](preprints/six-suffix/paper.pdf) |
| <a id="ch-e2"></a>CH-E2 | Zalgaller's maximum-volume problem over all rectifiable curves of fixed length in d≥3; in d=3, establish or refute the helix value 1/(18√3π). | §II.4 | [122](preprints/paths-beyond-convex-curves/paper.pdf), [128](preprints/disjoint-vertex-stars/paper.pdf) |
| <a id="ch-e3"></a>CH-E3 | Determine max vol(conv Γ)/Lᵈ over connected sets Γ of length L in d≥3. | §II.4 | [129](preprints/balanced-width-correction/paper.pdf) |
| <a id="ch-f1"></a>CH-F1 | Give a direct combinatorial/bijective proof of ω(D)r(D)=6H(D), for positive D≡0 or 3 mod 4, 9∤D, D≢2 mod 3, using the source's weights and representation conventions. | §II.10 | [040](preprints/hexagons-and-binary-forms/paper.pdf) |
| <a id="ch-g1"></a>CH-G1 | Supply exact, independently checkable certificates for the finite cap/residue cover in the long-range d=3 theorem, and for any new small-n witnesses. | §II.6, II.8–10 | [010](preprints/polycube-volume-interval/paper.pdf), [011](preprints/polycube-spectrum-above-19/paper.pdf), [017](preprints/polycube-excess-nineteen/paper.pdf) |
| <a id="ch-g2"></a>CH-G2 | Certify the thresholds at 12 and 13, small lists and extra-cell congruences. | §II.6, II.8–10 | [025](preprints/polyiamond-row-changes/paper.pdf) |
| <a id="ch-g3"></a>CH-G3 | Characterize equality in the local apex estimate for δ = 0. | §II.6, II.8–10 | [020](preprints/polyiamond-apex-sharpness/paper.pdf) |
| <a id="ch-g4"></a>CH-G4 | Check the seven-hendecagon discrepancy and certify Table II.1. | §II.6, II.8–10 | [032](preprints/hendecagons-and-exact-hulls/paper.pdf) |
| <a id="ch-g5"></a>CH-G5 | Formalize the 3D layer inequality, the low-excess classifications and the geometric reductions behind the enumerations. | §II.6, II.8–10 | [018](preprints/polyhex-area-spectrum/paper.pdf), [023](preprints/polyiamond-classification/paper.pdf), [040](preprints/hexagons-and-binary-forms/paper.pdf) |
