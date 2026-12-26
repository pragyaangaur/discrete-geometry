# Closing report · 26 December 2026

The project began with [Sascha Kurz’s monograph](https://arxiv.org/abs/2612.18485). One question asks which volumes the convex hull of a connected set of cubes can have. A second asks how a fixed total length should be arranged to enclose the most space. The answers depend on the dimension and on which lengths are prescribed. The [question index](QUESTIONS.md) connects all seven questions in §II.11 to the papers, including partial answers and counterexamples.

## What the archive contains

| Collection | Manuscripts | PDF pages | Lean axiom reports |
|---|---:|---:|---:|
| [Convex hulls](PAPERS.md) | 154 | 918 | 1,668 |
| [Finite geometry and codes](finite-geometry/MANUSCRIPTS.md) | 40 | 88 | 864 |
| Total | 194 | 1,006 | 2,532 |

Convex-hull papers 001–007 have their principal statements checked in the specified models. Papers 008–154 have supporting formalizations. The 40 finite-geometry papers have 145 indexed principal declarations. Several declarations can establish parts of one result. The counts measure coverage, not discoveries. The [Lean index](lean/theorems.json) gives the names and the [verification file](finite-geometry/verification.json) records evidence, hashes and source credit. See the [build instructions](README.md#verification).

Seventeen of the finite-geometry manuscripts also appear in the [Palomar companion repository](https://github.com/pragyaangaur/discrete-geometry-palomar/tree/71933979de849c10a813bd46d33e26bd4cf46916). A mechanical preflight checks a formalization. It does not establish registration, priority or independent mathematical review. The source supplement is not distributed here.

The convex-hull build and its 1,668 reports passed again at closure. The full finite-geometry library built in the research checkout. Its 864 report requests match the earlier successful audit. The closing recount checked names, file hashes and page totals. The complete axiom replay was interrupted during the closing run. Counts include requests from the two audited libraries only.

## Results to examine

- [Paper 061](preprints/gori-counterexample/paper.pdf) gives a higher-dimensional counterexample for connected segments. [Paper 154](preprints/six-suffix/paper.pdf) leaves 34 unordered pairs in the eight-segment disk comparison. The computer-assisted seven-segment argument has a separate [audit](docs/SEVEN_AUDIT.md).
- [FG002](finite-geometry/manuscripts/affine-avoider-minimum/paper.pdf) gives a direct proof of the source minimum and classifies equality. [FG026](finite-geometry/manuscripts/affine-low-spectrum/paper.pdf) determines the entire positive spectrum below four times the scale factor.
- [FG025](finite-geometry/manuscripts/rank-metric-counterexample/paper.pdf) constructs a two-sided extension failure for every field order above two. FG031 and FG038 establish a sharp dimension threshold for the distinct left-extension problem.
- FG036 and FG037 establish an exact rank-two saturation minimum of five for degree-five extensions. FG039 gives feasible block lengths for binary 2-by-2 radius-one perfect sum-rank codes. FG040 gives exact special-direction minima of seven and six for 26 and 39 points in the affine plane of order 13.
- FG006 gives identifying codes of sizes 34 and 47 for alphabets of size six and seven. Searches for smaller sets were inconclusive. FG017 combines a Lean reduction with a separately replayed RUP certificate of 871,158 additions. FG032 uses two exhaustive searches for its upper bound. Neither finite refutation was replayed in the Lean kernel.
- The counts in FG033–FG035 concern prescribed ruling lines. The unrestricted minimum length of a four-dimensional minimal code over the field of seven elements does not follow. Failed searches cannot exclude a configuration.

Pragyaan Gaur developed this work with substantial AI assistance, including Astra 6.3, in mathematical reasoning, code, formalization and writing. The individual manuscripts credit prior work and supplied results. Independent review of the arguments, correspondence between formal and informal statements, and literature priority remains pending.
