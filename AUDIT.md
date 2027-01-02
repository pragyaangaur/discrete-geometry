# Which questions remain open?

Literature screen · 26 December 2026 · [Full register](QUESTIONS.md) · [Decisions and search terms](audit.json)

Count one family per distinct mathematical objective. A yes/no milestone and its optimization problem share a count. Separate feasible classes count separately, including curves and branching connected sets. Composite rows and narrower versions of another target add zero. Some rows contain several parameters or subsidiary questions.

Likely open means the identified residual question survived this search. It is a working judgment, not proof of absence. Searches used public web and arXiv results, including abstracts, alongside the source register and manuscript claims. Related sources give context or partial results. They need not explicitly assert openness. Coverage varies by topic. We did not independently referee the manuscripts or check every cited proof.

Uncertain cases are excluded. We also set aside claimed solutions pending review, prior results, counterexamples and tasks that only request verification. A proof gap could reopen a target. Follow each ID for the original question, provenance and local evidence.

### Second pass on the 20 uncertain entries

Of the original 20, 19 now contribute one narrowed question each. F19 has a matching diameter table. The [final checks on F11 and F20](RESIDUALS.md) isolate the extension and identity problems that remain. The other 95 decisions carry over from the first pass.

The judgments below apply to the narrower questions stated here. In particular, F26 counts degree six and F40 counts length nine. Section and page references refer to the 23 December supplement described in the [register](QUESTIONS.md#finite-geometry-and-codes). Search terms are recorded by ID in audit.json.

| Decision | Rows |
|---|---:|
| [Likely open](#likely-open) | 38 |
| [Status uncertain](#status-uncertain) | 0 |
| [Grouped with another entry](#grouped-with-another-entry) | 18 |
| [Composite overview](#composite-overview) | 2 |
| [Proposed answer or refutation](#proposed-answer-or-refutation) | 23 |
| [Prior result](#prior-result) | 19 |
| [Verification task](#verification-task) | 15 |

## Likely open

| ID | Assessment | Related literature |
|---|---|---|
| [CH-E2](QUESTIONS.md#ch-e2) | Sharp volume for a unit-length rectifiable curve, including the spatial helix question. Higher-dimensional counterexamples do not settle dimension three. | [Source](https://mathoverflow.net/questions/83026) |
| [CH-E3](QUESTIONS.md#ch-e3) | Sharp volume over connected sets of fixed length. Paper 129 restricts possible finite optimizers without giving the supremum. Branching distinguishes this from curves. | [Source](https://journalofconvexanalysis.com/articles/jca14005/) |
| [F01](QUESTIONS.md#f01) | For the seven (q,d) pairs in F01, can a nonclassical ovoid admit a cyclic stabilizer of order d? The supplement (Contribution 01, p. 12) reportedly separates proper divisors of q+1 from the full order; that supplement is not publicly available, and this separation has not been independently verified here. The linked public reference, Abdukhalikov et al. (2025), describes the known ovoids in the cyclic presentation but does not classify these stabilizers or establish the divisor separation. | [Source](https://doi.org/10.1007/s10623-025-01695-9) |
| [F03](QUESTIONS.md#f03) | Do Cameron–Liebler line classes in PG(3,7) exist at x=21 or 24? Gavrilyuk–Matkin's pattern-counting systems remain underdetermined for both parameters (138 unknowns versus rank 45 at x=21, and 178 versus rank 58 at x=24). The known Bruen–Drudge construction gives x=(q²+1)/2=25 for q=7, a separate existence case. The supplement (Contribution 03, p. 20) reportedly claims non-existence at x=18, but is not publicly available and that claim has not been independently verified here. The linked public reference, Gavrilyuk and Matkin (2018), classifies Cameron–Liebler line classes in PG(3,5) and establishes uniform non-existence results for q≤5, but does not resolve existence at x=18, 21, 24 in PG(3,7). | [Source](https://arxiv.org/abs/1803.10442) |
| [F04](QUESTIONS.md#f04) | Classify equality up to affine transformations at sizes 26 and 39. FG040 gives minima. The external obstruction treats size 52. | [Source](https://arxiv.org/abs/2609.20495) |
| [F05](QUESTIONS.md#f05) | Maximize pairwise disjoint projective copies of the trace set of size q³+q²+1 in PG(2,q³). Theorem 1.3 gives small multifold sets. The newer orbit constructions and the nine copies at q=3 in §05 give lower bounds. No matching general upper bound located. | [Source](https://arxiv.org/abs/2512.24689) · [Source 2](https://www.alphaxiv.org/abs/2612.trace-construction-disjoint-copies-multifold-blocking-sets) |
| [F06](QUESTIONS.md#f06) | Does a balanced regular Singer hyperoval exist for every power of four? Ordinary arc coloring does not impose this balance. Supplement §06 gives examples at 4⁸ and 4¹⁰. Its class-number prediction on pp. 39–40 concerns only a special family with 3 dividing m and 27 not dividing m. | [Source](https://arxiv.org/abs/2601.19043) |
| [F07](QUESTIONS.md#f07) | For every even m, can a full Frobenius orbit of coefficients give a punctured-parabola cap over F_(3^m)? Is the binary constraint rank always ⌈(m²+2)/6⌉? Grace–Voloch give the rank bound. Supplement p. 44 reports tests through 64, leaving the uniform statements unresolved. | [Source](https://arxiv.org/abs/2602.05254) |
| [F08](QUESTIONS.md#f08) | Determine equality types at 3r. FG026 gives attainable sizes, not all realizations. The related construction concerns k=3. | [Source](https://arxiv.org/abs/2505.24072) |
| [F09](QUESTIONS.md#f09) | Is the 3q bound sharp at primes above five? FG015 treats five. General affine partition theory leaves a line-and-singleton restriction to check. | [Source](https://doi.org/10.1007/s10623-023-01263-z) |
| [F11](QUESTIONS.md#f11) | Can a 34-plane partial spread with the specified H6 holes realize one of the 152 local six-line choices inside their span? [Exact extension test and local enumeration](RESIDUALS.md#f11). The partition type alone omits the prescribed holes. | [Source](https://arxiv.org/abs/2611.41770) · [Source 2](https://epub.uni-bayreuth.de/id/eprint/2920/1/netcod16_arxiv.pdf) · [Source 3](https://epub.uni-bayreuth.de/id/eprint/6861/1/vsp.pdf#page=26) |
| [F13](QUESTIONS.md#f13) | Do PG(21,2) and PG(23,2) admit line parallelisms invariant under a Singer cycle? The Preparata-like constructions do not guarantee this action. Section 13 reports odd dimensions through 19 and a partial lift for 23. Verifying the dimension-11 certificate is separate. | [Source](https://arxiv.org/abs/2508.19901) |
| [F14](QUESTIONS.md#f14) | Can 119 lines cover all planes by containment in PG(5,2)? Compare Kovács–Nagy–Szabó, Table 5.1. Later in §14 the conditional exclusion of 118 also excludes smaller covers by enlargement. The local argument permits degree four at 119. Do not count the earlier 117-line profiles separately. | [Source](https://arxiv.org/abs/2410.07937) |
| [F15](QUESTIONS.md#f15) | For non-Maiorana–McFarland vectorial bent maps with three output bits, can affine spaces maximizing graph intersection at each codimension be chosen nested? The geometric weight interpretation gives individual maxima as objectives. Section 15A’s 360 samples do not establish nesting in general. Only this chain question is counted. | [Source](https://arxiv.org/abs/2512.16327) |
| [F16](QUESTIONS.md#f16) | Existence of a 42-line resolving family in PG(6,2). The verified 43-line witness establishes an upper bound of 43. A lower bound of 40 is reported in Kurz's internal supplement, Contribution 16, pp. 107–108; that supplement is not publicly available, and its lower-bound argument has not been independently audited here. The linked public background reference, Bailey–Meagher (2011), gives general Grassmann-graph bounds but does not establish the specific lower bound of 40. | [Source](https://www.math.mun.ca/rbailey00/papers/grassmann.pdf) |
| [F17](QUESTIONS.md#f17) | Determine the binary chromatic number at (9,4). Large-field results do not settle q=2 and FG020 covers a smaller reduction. | [Source](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v26i1p50) |
| [F18](QUESTIONS.md#f18) | Existence over some q greater than two. FG017 excludes two. Classification under symmetry assumptions does not cover arbitrary graphs. | [Source](https://arxiv.org/abs/2601.22148) |
| [F20](QUESTIONS.md#f20) | Does the corrected three-block flag formula hold for every operator? [Counterexample and necessary multiplier](RESIDUALS.md#f20). The general profile count already exists. The printed prefactor fails, and the corrected factor is forced by irreducible operators. | [Source](https://arxiv.org/abs/2605.01747) · [Source 2](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/subspace-profiles-over-finite-fields-and-qwhittaker-expansions-of-symmetric-functions/B1955D147D288C80945FDEC418A79639) · [Source 3](https://arxiv.org/abs/1208.0851) |
| [F21](QUESTIONS.md#f21) | Extend four-vector windows to further dimensions. The 2026 construction treats affine planes and linear 3-subspaces. | [Source](https://arxiv.org/abs/2607.05767) |
| [F22](QUESTIONS.md#f22) | General middle-level Hamiltonicity at k at least five. Small parameter constructions do not give the universal case. | [Source](https://arxiv.org/abs/1303.7110) |
| [F24](QUESTIONS.md#f24) | Count strong blocking completions modulo the setwise stabilizer in PGL(4,q) of the prescribed ruling lines, varying the cross-ratio for four lines. Section 24 counts labeled choices. Eberhard treats sharply transitive subsets of PGL₂, which addresses a special exact-cover case only. | [Source](https://arxiv.org/abs/2105.02760) |
| [F25](QUESTIONS.md#f25) | Determine the unrestricted minimum over F7. The three-line family in FG033–035 cannot exclude shorter codes outside the family. | [Source](https://www.sciencedirect.com/science/article/pii/S0012365X2300362X) |
| [F26](QUESTIONS.md#f26) | For a binary system in three coordinates over F₆₄, is dimension five enough for rank-two saturation? Section 26, p. 134 reports 5–6 and samples only 200 candidates of dimension five. Degree four is settled at five by Zullo’s lower bound and the trace construction. The even-degree family with m=2r and r≥4 misses r=3. FG037 covers degree five. | [Source](https://arxiv.org/abs/2402.14387) · [Source 2](https://arxiv.org/abs/2306.17081) |
| [F27](QUESTIONS.md#f27) | Attain the packing bound for all q at least eight in the indicated projective plane. FG022 gives necessary conditions and disjointness alone is insufficient. | [Source](https://doi.org/10.1002/jcd.21972) |
| [F28](QUESTIONS.md#f28) | In the binary k=3, m=7 case, does a non-extendable length-five MRD code exist? Bartoli et al., Remark 5.1, give length six. Their infinite family has k=2. Section 28 finds extensions for one five-dimensional restriction, leaving other five-spaces to consider. Uniqueness is a separate issue. | [Source](https://arxiv.org/abs/2603.27748) |
| [F29](QUESTIONS.md#f29) | Minimize ambient dimensions for a genuine two-sided failure. FG025 supplies examples and FG038 addresses the different left-extension threshold. | [Source](https://arxiv.org/abs/2304.13341) |
| [F31](QUESTIONS.md#f31) | Classify the binary 2 by 2 perfect codes up to equivalence. FG039 settles lengths. Nonexistence restrictions alone do not classify switch components. | [Source](https://arxiv.org/abs/2508.20940) |
| [F32](QUESTIONS.md#f32) | Which t≥4 admit two perfect weight-five difference families on 20t+1 points whose matched pairs satisfy the binary labeling equations of §32, Prop. 5.2? This would yield 2t blocks at 40t+2. The source reports failure for t=1,2 and success at 3. An optimal packing at 162 alone does not establish a lift. | [Source](https://doi.org/10.3390/axioms15010035) · [Source 2](https://smb.math.bas.bg/mem/index.php/memjournal/article/view/255) |
| [F33](QUESTIONS.md#f33) | Classify 35-word Chebyshev-distance-four arrays on seven symbols with noncyclic stabilizer under position permutations and optional value reversal. Section 33 reports 31 shift classes. The recent P(2d,d) formula concerns length eight at d=4 and gives no stabilizer classification here. | [Source](https://arxiv.org/abs/2612.20285) · [Source 2](https://arxiv.org/abs/2302.12855) |
| [F34](QUESTIONS.md#f34) | Can 14 permutations in S₇ attain pairwise Kendall distance at least ten? Section 34 places P(7,10) between 13 and 21. The recent spectral improvements at lengths seven and eight target distance four. FG032 treats eleven. | [Source](https://arxiv.org/abs/2406.06029) · [Source 2](https://arxiv.org/abs/2611.14819) |
| [F35](QUESTIONS.md#f35) | Determine all-distance lengths for the stated k,b families after removing known regimes. Large distances and small binary cases have results. | [Source](https://arxiv.org/abs/2507.07728) |
| [F36](QUESTIONS.md#f36) | For 18 unrestricted heads only periods 262080 and 262116 can improve on 262044, since 36 divides the period. The §36 optimum assumes equal spacing. Shi–Dai require length twice an odd prime and 18/2=9. | [Source](https://arxiv.org/abs/2611.36149) · [Source 2](https://etzion.net.technion.ac.il/files/2016/02/P54.pdf) |
| [F38](QUESTIONS.md#f38) | Can ≤69 binary eight-bit centers cover all 512 nine-bit targets by one insertion? FG010 verifies 70. Section 38 gives 62–70. The density results and recent large-alphabet bounds located do not decide this binary threshold. Cyclic centers in F39 impose an extra constraint. | [Source](https://arxiv.org/abs/2606.15379) · [Source 2](https://arxiv.org/abs/2409.06425) |
| [F39](QUESTIONS.md#f39) | Determine exact finite cyclic insertion minima beyond FG011. The asymptotic order is now known. Explicit deletion constructions address a different direction. | [Source](https://arxiv.org/abs/2612.22538) |
| [F40](QUESTIONS.md#f40) | Determine D(9,2) for downward radius two. Lengths seven and eight are now closed: D(7,2)=14 (Lean kernel) and D(8,2)=23 (hybrid Lean 4.36.0 reduction + pure-RUP LRAT, HAS_RAT=0, not replayed in Lean). FG030 gives 33–40 and an exact 40-word upper witness at length nine; the length-seven follow-up gives 35–40 unconditionally and 36 conditionally on D(8,2)>=23; the length-eight follow-up lifts D(9,2)>=36 via lower9_from8. Exact D(9,2) (in 36–40) remains open. | [Source](https://people.math.sc.edu/cooper/codes.pdf#page=14) |
| [F42](QUESTIONS.md#f42) | Determine the unrestricted identifying minima across alphabets four through seven. FG006 gives upper bounds. Linear and group restrictions cannot exclude all smaller sets. | [Source](https://arxiv.org/abs/2603.19031) |
| [F43](QUESTIONS.md#f43) | Determine A(32,12,15). The public 646-word construction gives a lower bound only. Finding 647 is a milestone within this question. | [Source](https://applelamps.github.io/codeword-research/) |
| [K07](QUESTIONS.md#k07) | Only the general higher-dimensional spectrum is counted. The three-dimensional claims in 009–017 need review. | [Source](https://arxiv.org/abs/2612.18485) |

## Status uncertain

No entries currently in this category.

## Grouped with another entry

| ID | Assessment | Related literature |
|---|---|---|
| [CH-A1](QUESTIONS.md#ch-a1) | [K01](QUESTIONS.md#k01) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-A2](QUESTIONS.md#ch-a2) | [K01](QUESTIONS.md#k01) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-B1](QUESTIONS.md#ch-b1) | [H01](QUESTIONS.md#h01) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-B2](QUESTIONS.md#ch-b2) | [H01](QUESTIONS.md#h01) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-B3](QUESTIONS.md#ch-b3) | [H02](QUESTIONS.md#h02) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-B4](QUESTIONS.md#ch-b4) | [H02](QUESTIONS.md#h02) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-B6](QUESTIONS.md#ch-b6) | [H04](QUESTIONS.md#h04) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-B7](QUESTIONS.md#ch-b7) | [H17](QUESTIONS.md#h17) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-C1](QUESTIONS.md#ch-c1) | [K02](QUESTIONS.md#k02) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-C2](QUESTIONS.md#ch-c2) | [H05](QUESTIONS.md#h05) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-D1](QUESTIONS.md#ch-d1) | [K03](QUESTIONS.md#k03) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-D2](QUESTIONS.md#ch-d2) | [K06](QUESTIONS.md#k06) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [CH-F1](QUESTIONS.md#ch-f1) | [K05](QUESTIONS.md#k05) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [H07](QUESTIONS.md#h07) | [K01](QUESTIONS.md#k01) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [H13](QUESTIONS.md#h13) | [K05](QUESTIONS.md#k05) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [H14](QUESTIONS.md#h14) | [K02](QUESTIONS.md#k02) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [H19](QUESTIONS.md#h19) | [K01](QUESTIONS.md#k01) · Same target, component or restricted case. Retain the original statement for scope. | See register |
| [H20](QUESTIONS.md#h20) | [K04](QUESTIONS.md#k04) · Same target, component or restricted case. Retain the original statement for scope. | See register |

## Composite overview

| ID | Assessment | Related literature |
|---|---|---|
| [H21](QUESTIONS.md#h21) | Split across K03 and K06. Enumeration for special sizes does not add a new family. | See register |
| [K04](QUESTIONS.md#k04) | Umbrella for CH-E2 and CH-E3 plus prescribed-length segments. Paper 154 leaves comparisons. No extra count for the umbrella. | [Source](https://arxiv.org/abs/2612.18485) |

## Proposed answer or refutation

| ID | Assessment | Related literature |
|---|---|---|
| [CH-B5](QUESTIONS.md#ch-b5) | See linked manuscript evidence for CH-B5. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-C3](QUESTIONS.md#ch-c3) | See linked manuscript evidence for CH-C3. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-C4](QUESTIONS.md#ch-c4) | See linked manuscript evidence for CH-C4. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-C5](QUESTIONS.md#ch-c5) | See linked manuscript evidence for CH-C5. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-C6](QUESTIONS.md#ch-c6) | See linked manuscript evidence for CH-C6. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-E1](QUESTIONS.md#ch-e1) | Paper 061 gives a counterexample in dimension four. | [Source](https://hexagonmath.org/abs/2612.03560v1) |
| [H01](QUESTIONS.md#h01) | written classification and arithmetic necessity for m = 10, pending review | [Source](https://arxiv.org/abs/2612.18485) |
| [H02](QUESTIONS.md#h02) | written necessity for m = 11 and m = 13, pending review | [Source](https://arxiv.org/abs/2612.18485) |
| [H03](QUESTIONS.md#h03) | proved by hand | [Source](https://arxiv.org/abs/2612.18485) |
| [H04](QUESTIONS.md#h04) | computer-assisted spectrum for all n ≥ 12, pending independent review | [Source](https://arxiv.org/abs/2612.18485) |
| [H05](QUESTIONS.md#h05) | written proof of Conjecture A for every size, pending independent review | [Source](https://arxiv.org/abs/2612.18485) |
| [H08](QUESTIONS.md#h08) | proved by hand (the maximum hull area is n + ⌊n²/4⌋ for every n ≥ 1, through X + Y ≤ N + max(c, e) for a king spanning tree) | [Source](https://hexagonmath.org/abs/2612.04683v2) |
| [H10](QUESTIONS.md#h10) | 10a proved. Paper 018 refutes 10b at 85 cells and gives a corrected computer-assisted classification for all n, pending review. | [Source](https://hexagonmath.org/abs/2612.07107v1) |
| [H11](QUESTIONS.md#h11) | proved by hand (coefficient 1/2 for connected complement; coefficient 1/4 without topology hypotheses) | [Source](https://arxiv.org/abs/2612.18485) |
| [H12](QUESTIONS.md#h12) | refuted (every d ≥ 2 and every choice of lengths; Gori's upper bound, Step 0 and the sign normalisation are now proved as well, so nothing is assumed) | [Source](https://arxiv.org/abs/2612.18485) |
| [H15](QUESTIONS.md#h15) | proved in the coordinate model | [Source](https://arxiv.org/abs/2612.18485) |
| [H16](QUESTIONS.md#h16) | refuted as a universal half-polygon limit-shape claim by the three-arm hexagonal family; the necessary equidistribution condition remains valid | [Source](https://arxiv.org/abs/2612.18485) |
| [H17](QUESTIONS.md#h17) | written proof for n ≥ 1280 and interval certificate for 144 ≤ n < 1280, pending review. Smaller sizes remain separate. | [Source](https://arxiv.org/abs/2612.18485) |
| [K01](QUESTIONS.md#k01) | See Paper 008. General argument proposed, independent review pending. | [Source](https://hexagonmath.org/abs/2612.07658v2) |
| [K02](QUESTIONS.md#k02) | See Paper 023, 024. General argument proposed, independent review pending. | [Source](https://arxiv.org/abs/2612.18485) |
| [K03](QUESTIONS.md#k03) | See Paper 078. The proposed algorithm returns exact maximizers. A simpler formula is a separate goal. | [Source](https://arxiv.org/abs/2612.18485) |
| [K05](QUESTIONS.md#k05) | See Paper 040. Arithmetic bijection proposed. An elementary variant would be a refinement. | [Source](https://hexagonmath.org/abs/2612.08245v1) |
| [K06](QUESTIONS.md#k06) | See Paper 083. The fixed-k algorithm enumerates minimizers. No closed form is assumed. | [Source](https://arxiv.org/abs/2612.18485) |

## Prior result

| ID | Assessment | Related literature |
|---|---|---|
| [F19](QUESTIONS.md#f19) | The span comparison is tabulated. Translation to minimum zero preserves differences, so OEIS A392461 gives exactly this diameter. For 8–12 marks the entries are 18, 23, 29, 36, 44 and the table continues through 19 marks. A393605 counts optima. Applying the orbit-code criterion still requires its field and distance hypotheses (§19, k=3 caveat). No general code classification inferred. | [Source](https://oeis.org/A392461) · [Source 2](https://oeis.org/A393605) · [Source 3](https://arxiv.org/abs/2501.03802) |
| [H09](QUESTIONS.md#h09) | Previously tabulated in OEIS A096004. | [Source](https://oeis.org/A096004) |
| [H22](QUESTIONS.md#h22) | proved (published) | [Source](https://arxiv.org/abs/2612.18485) |
| [H23](QUESTIONS.md#h23) | proved by Kurz (Part II, unrefereed); now checked in Lean | [Source](https://arxiv.org/abs/2612.18485) |
| [H24](QUESTIONS.md#h24) | proved by Kurz | [Source](https://arxiv.org/abs/2612.18485) |
| [H25](QUESTIONS.md#h25) | proved by Kurz; now checked in Lean | [Source](https://arxiv.org/abs/2612.18485) |
| [H26](QUESTIONS.md#h26) | proved by Kurz; now checked in Lean | [Source](https://arxiv.org/abs/2612.18485) |
| [H27](QUESTIONS.md#h27) | proved by Kurz; now checked in Lean | [Source](https://arxiv.org/abs/2612.18485) |
| [H28](QUESTIONS.md#h28) | proved by Kurz; now checked in Lean | [Source](https://arxiv.org/abs/2612.18485) |
| [H29](QUESTIONS.md#h29) | proved by Kurz | [Source](https://arxiv.org/abs/2612.18485) |
| [H30](QUESTIONS.md#h30) | Proved by Kurz. Paper 040 gives a bijection for the admissible residues of II.11(5), pending review. | [Source](https://arxiv.org/abs/2612.18485) |
| [H31](QUESTIONS.md#h31) | proved by Kurz | [Source](https://arxiv.org/abs/2612.18485) |
| [H32](QUESTIONS.md#h32) | proved by Kurz | [Source](https://arxiv.org/abs/2612.18485) |
| [H33](QUESTIONS.md#h33) | proved by Kurz | [Source](https://arxiv.org/abs/2612.18485) |
| [H34](QUESTIONS.md#h34) | proved by Kurz | [Source](https://arxiv.org/abs/2612.18485) |
| [H35](QUESTIONS.md#h35) | proved by Kurz | [Source](https://arxiv.org/abs/2612.18485) |
| [H36](QUESTIONS.md#h36) | proved by Kurz; now checked in Lean | [Source](https://arxiv.org/abs/2612.18485) |
| [H37](QUESTIONS.md#h37) | proved by Kurz | [Source](https://arxiv.org/abs/2612.18485) |
| [H40](QUESTIONS.md#h40) | proved (for every n in all three tilings) | [Source](https://arxiv.org/abs/2612.18485) |

## Verification task

| ID | Assessment | Related literature |
|---|---|---|
| [CH-G1](QUESTIONS.md#ch-g1) | See linked manuscript evidence for CH-G1. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-G2](QUESTIONS.md#ch-g2) | See linked manuscript evidence for CH-G2. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-G3](QUESTIONS.md#ch-g3) | See linked manuscript evidence for CH-G3. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-G4](QUESTIONS.md#ch-g4) | See linked manuscript evidence for CH-G4. | [Source](https://arxiv.org/abs/2612.18485) |
| [CH-G5](QUESTIONS.md#ch-g5) | Formalization gaps only. | [Source](https://arxiv.org/abs/2612.18485) |
| [F02](QUESTIONS.md#f02) | Reconstruct reported automorphism exclusions. | See register |
| [F10](QUESTIONS.md#f10) | Profile enumeration and certificate replay as stated. | See register |
| [F12](QUESTIONS.md#f12) | Verify the transitive result. Unrestricted existence needs its own parameter statement. | See register |
| [F23](QUESTIONS.md#f23) | The standard adjacency case is reported settled. Clarify alternatives before counting. | See register |
| [F37](QUESTIONS.md#f37) | Reproduce constructions and infeasibility logs. | [Source](https://arxiv.org/abs/2409.12417) |
| [F41](QUESTIONS.md#f41) | Reproduce the reported eight classes rather than reasserting the classification as open. | See register |
| [H06](QUESTIONS.md#h06) | uniform row identities and exact finite checks in Paper 025, pending review | [Source](https://arxiv.org/abs/2612.18485) |
| [H18](QUESTIONS.md#h18) | Review the replacement argument separately from H27, which concerns the original counterexample. | See register |
| [H38](QUESTIONS.md#h38) | proved (finite range) | [Source](https://arxiv.org/abs/2612.18485) |
| [H39](QUESTIONS.md#h39) | verified by computer; Theorem C arithmetic proved | [Source](https://arxiv.org/abs/2612.18485) |

## Corrections

Open an issue with the ID, exact statement, source link, theorem or page and the hypotheses that match. Update audit.json and regenerate both directories when changing a decision.
