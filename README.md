<h1 align="center">Discrete Geometry</h1>

<p align="center">Open research in convex hulls, finite geometry and codes</p>

<p align="center">
  <a href="PAPERS.md"><img src="https://img.shields.io/badge/manuscripts-195-1554a3?style=for-the-badge" alt="195 manuscripts"></a>
  <a href="PAPERS.md"><img src="https://img.shields.io/badge/pages-1008-157f79?style=for-the-badge" alt="1,008 pages"></a>
  <a href="lean/theorems.json"><img src="https://img.shields.io/badge/Lean-4.36.0-553f91?style=for-the-badge" alt="Lean 4.36.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25339314"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25339314-1682D4?style=for-the-badge" alt="Zenodo DOI"></a>
  <a href="#palomar-registry"><img src="https://img.shields.io/badge/Palomar-16%20registered-8246AF?style=for-the-badge" alt="16 Palomar registry entries"></a>
</p>

**[Browse open problems and research tasks](PROBLEMS.md)** · [Papers](PAPERS.md) · [Lean library](lean/README.md) · [Experiments](EXPERIMENTS.md) · [Contribute](CONTRIBUTING.md)

**[Paper 195](preprints/kendall-six/paper.pdf)** gives a counterexample to the matrix assertion of [Conjecture 3.8](https://arxiv.org/pdf/2303.02349v1#page=9) at the prime 3. The [Lean proof](lean/DiscreteGeometry/DiscreteGeometry/KendallSix.lean) establishes singularity on the right cosets. The general perfect-code question remains open.

The [literature audit](AUDIT.md) identifies **38 likely open families** among 115 overlapping entries. See the [final scope checks for F11 and F20](RESIDUALS.md). [Browse the shortlist](AUDIT.md#likely-open).

[![Illustrations of 38 likely open problem families, labelled by catalogue ID](assets/38-problems.png)](AUDIT.md#likely-open)

[What each diagram shows](DIAGRAMS.md) · [Full-size image](assets/38-problems.png)

## Work on a problem

Pick a question yourself or give this repository to your AI agent. You can start with this prompt.

> Read CONTRIBUTING.md and browse PROBLEMS.md. Find three questions that match my interests, check the linked papers and recent literature, and explain what remains unresolved. Pick one with me. Try a proof or a reproducible experiment. Check the result independently, record any gaps and prepare a pull request for my review.

You can contribute a new problem, a correction, a partial bound, a counterexample, a Lean proof or a complete paper. Search for the problem ID in [existing discussions](https://github.com/pragyaangaur/discrete-geometry/issues) and [pull requests](https://github.com/pragyaangaur/discrete-geometry/pulls) first.

**Your paper carries your name.** For papers developed through this project, open a PR with the manuscript, evidence and an entry in the table below. Wait until the PR is merged and your paper appears here before submitting it to Hexagon, Zenodo, arXiv or another venue. You choose where to publish. Check the venue’s preprint rules before opening a public PR.

[Paper format and PR checklist](CONTRIBUTING.md) · [Noncommercial reuse and attribution](LICENSE.md) · [Propose a problem](https://github.com/pragyaangaur/discrete-geometry/issues/new/choose)

## Community papers

The [original collection](PAPERS.md) remains available. Add new papers here in the same PR as the manuscript. Link the title to the PDF and the evidence to the source directory. Add the external link once published.

| Problem | Paper | Authors | Evidence | External publication |
|---|---|---|---|---|
| [F40](QUESTIONS.md#f40) | [A Lean verification of D(7,2)=14 for radius-two binary asymmetric covering codes](finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/paper.pdf) | Dabru Anikait | [Lean-verified follow-up to FG030 (length 7 exact; 8–9 open)](finite-geometry/manuscripts/asymmetric-cover-profile-exact-seven/) | — |
| [F40](QUESTIONS.md#f40) | [A hybrid verification of D(8,2)=23 for radius-two binary asymmetric covering codes](finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight/paper.pdf) | Dabru Anikait | [Hybrid verification: Lean 4.36.0 validity/analytic/relabeling lemmas + external enum/symmetry/pure-RUP LRAT (HAS_RAT=0); length 8 exact, 9 in 36--40](finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight/) | — |
<!-- community-papers -->

## How the project began

![Eight constructions from the papers](figures/discrete-geometry.png)

Take 100 unit squares. Let them touch at edges or corners, keep the whole thing connected, and stretch a rubber band around it. How much area can you trap inside?

**2,600 square units.** The squares themselves occupy just 100. [Paper 001](preprints/polyplet-maximum/paper.pdf) gives the sharp formula for any number of squares and a construction that reaches it.

I’m Pragyaan Gaur, founder and maintainer. This collection began when Sascha Kurz shared a [monograph on convex hulls of polyominoes](https://arxiv.org/abs/2612.18485) with me. The papers grew out of questions about arranging simple objects to make their convex hulls as large or as small as possible. I used AI to help develop the arguments, write code and formalize proofs in Lean.

The closing release adds [40 papers on finite geometry and codes](finite-geometry/MANUSCRIPTS.md). The [campaign report](CLOSURE.md) distinguishes new arguments, independent checks and partial results. Start with the [question index](QUESTIONS.md) to see what each paper leaves unresolved.

[Download the closing archive](https://github.com/pragyaangaur/discrete-geometry/releases/download/v2026.12.26/closing.zip) · [Machine-readable questions](questions.json)

## Published results

[![Paperlane status of the shared convex-hull library](https://pragyaangaur.dev/paperlane/lean/pragyaangaur/discrete-geometry.svg)](https://pragyaangaur.dev/paperlane/lean/pragyaangaur/discrete-geometry.html)

The papers below share the default `DiscreteGeometry` build. Individual badges show the latest Paperlane status for each paper. The report explains whether Lean covers the principal statement in its model or supporting results. See [proof scope](CLOSURE.md) for details. The finite-geometry target is checked separately.

| Paper | Title | Publication | Lean build |
|---:|---|---|---|
| [061](preprints/gori-counterexample/paper.pdf) | A counterexample to Gori's conjecture on the convex hull of connected segments | [Hexagon 2612.03560v1](https://hexagonmath.org/abs/2612.03560v1) · 18 December 2026 | [![Paperlane build for 2612.03560v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.03560.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.03560v1) |
| [122](preprints/paths-beyond-convex-curves/paper.pdf) | Rectifiable paths beyond the convex curve bound in dimensions six and seven | [Hexagon 2612.03709v1](https://hexagonmath.org/abs/2612.03709v1) · 18 December 2026 | [![Paperlane build for 2612.03709v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.03709.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.03709v1) |
| [007](preprints/polyiamond-area-spectrum/paper.pdf) | Every intermediate convex-hull area occurs for polyiamonds | [Hexagon 2612.04219v2](https://hexagonmath.org/abs/2612.04219v2) · 19 December 2026 | [![Paperlane build for 2612.04219v2](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.04219.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.04219v2) |
| [001](preprints/polyplet-maximum/paper.pdf) | The maximum convex-hull area of a square-grid polyplet | [Hexagon 2612.04683v2](https://hexagonmath.org/abs/2612.04683v2) · 20 December 2026 | [![Paperlane build for 2612.04683v2](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.04683.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.04683v2) |
| [026](preprints/connected-segments-corank-two/paper.pdf) | The largest convex hull of a connected system of $d+2$ segments | [Hexagon 2612.05219v1](https://hexagonmath.org/abs/2612.05219v1) · 21 December 2026 | [![Paperlane build for 2612.05219v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.05219.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.05219v1) |
| [029](preprints/convex-arcs-all-dimensions/paper.pdf) | Convex polygonal arcs with prescribed step lengths in arbitrary dimension | [Hexagon 2612.05770v1](https://hexagonmath.org/abs/2612.05770v1) · 22 December 2026 | [![Paperlane build for 2612.05770v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.05770.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.05770v1) |
| [006](preprints/dplus2-polycubes/paper.pdf) | Maximum convex-hull volume of polycubes with one more cell than a simplex | [Hexagon 2612.06719v2](https://hexagonmath.org/abs/2612.06719v2) · 23 December 2026 | [![Paperlane build for 2612.06719v2](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.06719.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.06719v2) |
| [018](preprints/polyhex-area-spectrum/paper.pdf) | The convex hull area spectrum of polyhexes | [Hexagon 2612.07107v1](https://hexagonmath.org/abs/2612.07107v1) · 24 December 2026 | [![Paperlane build for 2612.07107v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.07107.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.07107v1) |
| [008](preprints/perfect-polycubes/paper.pdf) | A tree criterion and a counting formula for polycubes of maximum convex hull volume | [Hexagon 2612.07658v2](https://hexagonmath.org/abs/2612.07658v2) · 25 December 2026 | [![Paperlane build for 2612.07658v2](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.07658.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.07658v2) |
| [040](preprints/hexagons-and-binary-forms/paper.pdf) | Lattice hexagons and marked binary quadratic forms | [Hexagon 2612.08245v1](https://hexagonmath.org/abs/2612.08245v1) · 26 December 2026 | [![Paperlane build for 2612.08245v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.08245.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.08245v1) |
| [147](preprints/final-array/paper.pdf) | Seven spatial segments of prescribed lengths and the last exceptional three-form | [Hexagon 2612.08819v1](https://hexagonmath.org/abs/2612.08819v1) · 27 December 2026 | [![Paperlane build for 2612.08819v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.08819.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.08819v1) · supporting lemmas |
| [148](preprints/binary-compression/paper.pdf) | Compression of binary determinant sums and a stronger variation bound for spatial paths | [Hexagon 2612.09823v1](https://hexagonmath.org/abs/2612.09823v1) · 28 December 2026 | [![Paperlane build for 2612.09823v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.09823.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.09823v1) · supporting lemmas |
| [149](preprints/eight-step-disks/paper.pdf) | A defect bound for three-forms in eight dimensions and a volume inequality for spatial paths | [Hexagon 2612.10977v1](https://hexagonmath.org/abs/2612.10977v1) · 29 December 2026 | [![Paperlane build for 2612.10977v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.10977.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.10977v1) · supporting lemmas |
| [150](preprints/axial-trace/paper.pdf) | An axial trace bound for three-forms near a simple form in eight dimensions | [Hexagon 2612.11691v1](https://hexagonmath.org/abs/2612.11691v1) · 30 December 2026 | [![Paperlane build for 2612.11691v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.11691.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.11691v1) · supporting lemmas |
| [151](preprints/virtual-block/paper.pdf) | Compressing three directions in a weighted determinant comparison for spatial paths | [Hexagon 2612.12910v1](https://hexagonmath.org/abs/2612.12910v1) · 31 December 2026 | [![Paperlane build for 2612.12910v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2612.12910.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2612.12910v1) · supporting lemmas |
| [152](preprints/trace-limit/paper.pdf) | A sharp limiting trace bound for three-forms in eight dimensions | [Hexagon 2701.00284v1](https://hexagonmath.org/abs/2701.00284v1) · 1 January 2027 | [![Paperlane build for 2701.00284v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2701.00284.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2701.00284v1) · supporting lemmas |
| [153](preprints/simple-restriction/paper.pdf) | A trace inequality for three-forms with a simple hyperplane restriction | [Hexagon 2701.01060v1](https://hexagonmath.org/abs/2701.01060v1) · 2 January 2027 | [![Paperlane build for 2701.01060v1](https://pragyaangaur.dev/paperlane/lean/hexagon/2701.01060.svg)](https://pragyaangaur.dev/paperlane/check.html?paper=hexagon%3A2701.01060v1) · supporting lemmas |

## Palomar Registry

The [Palomar Registry](https://palomar-registry.org/) lists **16 registrations** across seven convex-hull papers and nine papers on finite geometry and codes. Each entry identifies the exact Lean statements checked for that version. The paper links open the manuscripts.

| Paper | Result | Registry entry |
|---:|---|---|
| [001](preprints/polyplet-maximum/paper.pdf) | The maximum convex-hull area of a square-grid polyplet | [PALOMAR-2026-12-19-000214](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000214&version=1) |
| [002](preprints/reflex-corner-bound/paper.pdf) | A reflex-corner lower bound for square-cell convex hulls | [PALOMAR-2026-12-19-000215](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000215&version=1) |
| [003](preprints/odd-polygon-leading-term/paper.pdf) | The leading convex-hull area coefficient for odd regular polygon cells | [PALOMAR-2026-12-19-000217](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000217&version=1) |
| [004](preprints/even-polygon-limit-shapes/paper.pdf) | Asymptotically optimal polyhexes with a triangular limit hull | [PALOMAR-2026-12-21-000008](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000008&version=1) |
| [005](preprints/polyhex-spectrum-gap/paper.pdf) | A missing value in the convex-hull area spectrum of polyhexes | [PALOMAR-2026-12-19-000216](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000216&version=1) |
| [006](preprints/dplus2-polycubes/paper.pdf) | Maximum-volume polycubes with one more cell than a simplex | [PALOMAR-2026-12-19-000218](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000218&version=1) |
| [007](preprints/polyiamond-area-spectrum/paper.pdf) | Every intermediate convex-hull area occurs for polyiamonds | [PALOMAR-2026-12-19-000213](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000213&version=1) |
| [FG002](finite-geometry/manuscripts/affine-avoider-minimum/paper.pdf) | A direct sharp bound for binary affine avoiders | [PALOMAR-2027-01-01-000247](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000247&version=1) |
| [FG024](finite-geometry/manuscripts/rank-metric-extension/paper.pdf) | A large-alphabet extension theorem for rank-one-generated codes | [PALOMAR-2027-01-01-000248](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000248&version=1) |
| [FG025](finite-geometry/manuscripts/rank-metric-counterexample/paper.pdf) | A counterexample to the rank-one-generated rank-metric extension property | [PALOMAR-2027-01-01-000249](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000249&version=1) |
| [FG026](finite-geometry/manuscripts/affine-low-spectrum/paper.pdf) | The complete low-cardinality spectrum of binary affine avoiders | [PALOMAR-2027-01-01-000253](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000253&version=1) |
| [FG027](finite-geometry/manuscripts/rank-metric-sharpness/paper.pdf) | Sharpness of kernel-preserving extension bounds for rank-one-generated codes | [PALOMAR-2027-01-01-000250](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000250&version=1) |
| [FG029](finite-geometry/manuscripts/affine-spanning-minimum/paper.pdf) | Minimum sizes of affinely spanning binary hyperplane avoiders | [PALOMAR-2027-01-01-000251](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000251&version=1) |
| [FG030](finite-geometry/manuscripts/asymmetric-cover-profiles/paper.pdf) | Formal weight-profile bounds and small binary asymmetric covering codes | [PALOMAR-2027-01-01-000254](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000254&version=1) |
| [FG031](finite-geometry/manuscripts/rank-metric-boundary/paper.pdf) | Rank-metric extension at the field-size column-span boundary | [PALOMAR-2027-01-01-000255](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000255&version=1) |
| [FG033](finite-geometry/manuscripts/regulus-completion/paper.pdf) | Lower bounds and equality structure for cutting completions of prescribed regulus lines | [PALOMAR-2027-01-01-000252](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000252&version=1) |

The compared Lean statements, proofs and reproducibility metadata are in the [Palomar formalization repository](https://github.com/pragyaangaur/discrete-geometry-palomar).

## Selected results

| Objects | Result | Paper |
|---|---|---|
| Squares | For $n$ unit squares connected through edges or corners, the largest hull area is $n+\\lfloor n^2/4\\rfloor$. | [001](preprints/polyplet-maximum/paper.pdf) |
| Equilateral triangles | With $n$ edge-connected triangles, every whole number of cell areas from $n$ to $\\lfloor(n^2+10n+4)/12\\rfloor$ occurs. | [007](preprints/polyiamond-area-spectrum/paper.pdf) |
| Regular hexagons | The triangle result has a surprising contrast. No connected arrangement of 85 hexagons has a hull of exactly 90 hexagon areas. This is the first example in an infinite family of gaps near the minimum. | [018](preprints/polyhex-area-spectrum/paper.pdf) |
| Cubes | A test on an edge-coloured tree characterizes the polycubes of maximum hull volume and gives a counting formula up to symmetry. | [008](preprints/perfect-polycubes/paper.pdf) |
| Segments | Seven segments in four dimensions give a counterexample to Gori’s convex arc conjecture. The construction extends to every dimension $d\\geq4$ and every $n\\geq d+3$. | [061](preprints/gori-counterexample/paper.pdf) |
| Paths | An explicit path in seven dimensions beats the convex-curve volume benchmark by more than 1.1% at the same length. | [122](preprints/paths-beyond-convex-curves/paper.pdf) |

## Spatial paths

[Paper 147](preprints/final-array/paper.pdf) proposes a computer-assisted proof for seven spatial segments of arbitrary positive lengths. The [verification record](docs/SEVEN_AUDIT.md) explains how to replay the computations and which geometric arguments still need independent review.

For eight segments, [Paper 154](preprints/six-suffix/paper.pdf) brings the disk comparison to 23,357 of 23,391 unordered pairs. The remaining 34 pairs reduce to [nine direct comparisons](preprints/six-suffix/remaining.txt) and eight dependent averages. The general eight-segment problem remains open.

## Verification

These are research manuscripts awaiting independent review. Several develop parts of the same argument. The count of papers does not measure the number of independent discoveries.

| Coverage | Papers | What Lean checks |
|---|---:|---|
| Principal statements | 001–007 | The main statements within each paper’s specified mathematical model |
| Supporting results | 008–154 | Individual lemmas, estimates and finite calculations identified in the papers |
| Principal statement | [195](preprints/kendall-six/) | The determinant of the Kendall coset matrix vanishes at p = 3 |
| Mixed coverage | FG001–FG040 | See the [per-paper evidence](finite-geometry/MANUSCRIPTS.md) for the precise statements and separate computations |

The [catalogue](PAPERS.md) links each PDF to its source directory. Each directory includes a BibTeX entry. The [Lean index](lean/theorems.json) maps paper numbers to declarations. In the convex-hull library the term “Source” in the Lean comments refers to the [monograph](https://arxiv.org/abs/2612.18485).

With Lean installed through elan, Python 3 and ripgrep available, run the following from the repository root.

```sh
(cd lean/DiscreteGeometry && lake exe cache get)
bash scripts/check_lean.sh
bash scripts/check_finite_geometry.sh
python3 scripts/audit_finite_geometry.py --pages  # requires pdfinfo
```

The script builds the main Lean library, checks for proof placeholders and reports the axioms used by the indexed declarations. The accepted axioms are `propext`, `Classical.choice` and `Quot.sound`. The standalone files `CurveSupplement.lean` and `OutlierSupplement.lean` sit outside that build.

To try a computational proof, run the integer checker for [Paper 137](preprints/strict-spatial-cuts/paper.pdf). It verifies 9,634 linear and 499 quadratic exclusions using the Python standard library. The geometric reduction is a written argument.

```sh
python3 preprints/strict-spatial-cuts/verify.py
```

To typeset a manuscript, run `tectonic paper.tex` in its directory.

## Citation

The [26 December closing snapshot](https://github.com/pragyaangaur/discrete-geometry/releases/tag/v2026.12.26) is available on GitHub. The [Zenodo version](https://doi.org/10.5281/zenodo.25658397) preserves the same archive. Cite the [collection DOI](https://doi.org/10.5281/zenodo.25339314) for the evolving collection, or cite [the 17 December 2026 snapshot](https://doi.org/10.5281/zenodo.25339315) for its exact contents.

Please cite the individual manuscript using its `CITATION.bib` and include the commit hash for computations. Corrections are welcome through GitHub issues.
