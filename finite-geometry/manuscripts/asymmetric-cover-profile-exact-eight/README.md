# A hybrid verification of $D(8,2)=23$ for radius-two binary asymmetric covering codes

**Author:** Dabru Anikait
**Problem:** F40 (Binary asymmetric covering, radius 2)
**Directory:** `finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight/`
**Repository:** `https://github.com/pragyaangaur/discrete-geometry`
**Toolchain:** Lean 4.36.0, CaDiCaL 3.1.1 (commit `601d873c26b9061c6f35a5a39d59a18ed175010e`), `g++` (C++17), Python 3.10+

## Summary of results

This work establishes $D(8,2) = 23$ for downward radius-two binary asymmetric covering codes of length $8$, matching the 23-word witness `upper8` from FG030 (`FiniteGeometry.AsymmetricCover`). With the Lean-verified implication `lower9_from8` ($D(8,2) \ge 23 \implies D(9,2) \ge 36$) from `exact-seven`, this lifts the length-9 lower bound to $36$.

Following the FG017 pattern (`binary-regular-q-graph-nonexistence`), the proof is hybrid-verified:

- **Lean 4.36.0 kernel-verified (`[propext, Classical.choice, Quot.sound]` only):** validity and length of the 53-profile record (`AsymmetricCoverEightCore.lean`), the six analytic `triangle-slack-0` eliminations (`AsymmetricCoverEightAnalytic.lean`), and the $S_8$ relabeling and fixed-set invariance lemmas (`AsymmetricCoverEightLayouts.lean`).
- **External (not verified in the Lean kernel):** profile enumeration completeness (`scripts/solve8.py`), symmetry-cut and canonical CNF generation (`scripts/generateCnf8.py`, `scripts/phase5SymmetryCut.py`), and the 47 surviving profiles across 84 pure-RUP LRAT branches (`HAS_RAT=0`), checked independently by `scripts/lratTool.cpp`.

None of the Lean modules use `sorry`, `admit`, `native_decide`, `axiom`, or `opaque`.

## Claim-to-artifact map

All Lean paths are relative to `lean/DiscreteGeometry/`.

| Claim | Declaration | File |
| :--- | :--- | :--- |
| Layer upper bound on `Fin 8` | `layer8_le_choose` | `FiniteGeometry/AsymmetricCoverEightCore.lean` |
| 53-profile record length and validity at $(n,M)=(8,22)$ | `survivingProfiles8_length`, `survivingProfiles8_all_valid` | `FiniteGeometry/AsymmetricCoverEightCore.lean` |
| Triangle-slack-0 pairwise overlap $\le 2$ | `inter_card_le_two_of_triSlack0` | `FiniteGeometry/AsymmetricCoverEightAnalytic.lean` |
| Analytic elimination of `001263631`, `001263541`, `001263451` | `no_cover_triSlack0_a3_lt3` | `FiniteGeometry/AsymmetricCoverEightAnalytic.lean` |
| Analytic elimination of `001434541`, `010434451`, `001434451` | `no_cover_triSlack0_a5_eq4` | `FiniteGeometry/AsymmetricCoverEightAnalytic.lean` |
| $S_8$ relabeling preserves cardinality, layers, and covering | `relabel_card`, `relabel_layer`, `relabel_covers` | `FiniteGeometry/AsymmetricCoverEightLayouts.lean` |
| Stabilizer preserves fixed subset $F$ | `stabilizer_preserves_fixed` | `FiniteGeometry/AsymmetricCoverEightLayouts.lean` |
| 47 remaining profiles (84 branches, `HAS_RAT=0`) | Pure-RUP LRAT traces | `scripts/phase5SymmetryCut.py`, `scripts/lratTool.cpp` |

## Pure-RUP LRAT progression

At $(n,M)=(8,22)$, `scripts/solve8.py` enumerates `62` raw profiles and `53` surviving profiles. Six are eliminated analytically above. The remaining `47` are refuted across `84` pure-RUP LRAT branches (`HAS_RAT=0`):

| Stage | Certs | Trimmed lines | Notes |
| :--- | :---: | ---: | :--- |
| Phase 3 baseline | 80 | 15,683,370 | 3,921.00 MB ASCII |
| Phase 4 hybrid layouts | 84 | 8,208,474 | 1,905.48 MB ASCII (1.91x smaller) |
| Phase 5 `Stab(F)` `w=7` sorting | 84 | 7,506,542 | 2.09x smaller than Phase 3, peak branch `763,303` (`001354351:ov0_003`) |

Phase 5 reduced the top 6 profiles from `6,452,252` to `5,750,320` lines (`-701,932`, `-10.9%`):

| Profile | Phase 4 | Phase 5 | Delta | Peak branch |
| :--- | ---: | ---: | :---: | ---: |
| `001354351` (19 br) | 3,941,040 | 3,699,458 | -6.1% | 763,303 |
| `001264441` (1 br) | 739,427 | 539,688 | -27.0% | 539,688 |
| `001264351` (1 br) | 732,294 | 582,110 | -20.5% | 582,110 |
| `001256341` (1 br) | 388,378 | 318,653 | -18.0% | 318,653 |
| `001345441` (3 br) | 323,463 | 293,117 | -9.4% | 161,599 |
| `001345351` (3 br) | 327,650 | 317,294 | -3.2% | 158,591 |

## Scripts

Located in `finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight/scripts/`:

- `solve8.py`: enumerates the 62 raw and 53 surviving profiles at $(n,M)=(8,22)$ and provides `CnfBuilder`.
- `generateCnf8.py`: deterministic DIMACS generator for all 84 branches (`vars 1..256`, covering clauses `1..256`, cardinality, puncture, and layout clauses). Derives `expectedBranches()` in code, supports `--out-dir` and `--selftest`.
- `phase5SymmetryCut.py`: computes exact stabilizers $\mathrm{Stab}(F)$ and `w=7` sorting clauses for the top 6 profiles, with exhaustive $\binom{8}{a_7}$ self-tests (`--selftest`) and solver runner (`--run-sat`).
- `lratTool.cpp`: C++17 pure-RUP LRAT trimmer and checker (standard library only).
- `verify.py`: single-command verifier (`--mode replay`, `--mode selftest`, or `--mode regen`). Regenerates all 84 CNFs deterministically, validates `cnfSha256` and manifest completeness against `expectedBranches()`, and checks every `.lrat.gz` via `lratTool` with `HAS_RAT=0`. No `assert` statements are used in verification scripts so `python3 -O` cannot skip checks.

## Replay commands

Verify Lean modules and repository axiom audit from the repository root:

```bash
bash scripts/check_finite_geometry.sh
```

To run `scripts/check_axioms.py` standalone (it requires two positional arguments, the axiom-audit Lean file and the captured output):

```bash
cd lean/DiscreteGeometry
lake env lean FiniteGeometryAxioms.lean > /tmp/axioms.out
cd ../..
python3 scripts/check_axioms.py lean/DiscreteGeometry/FiniteGeometryAxioms.lean /tmp/axioms.out
```

Run script self-tests from `finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight/scripts/`:

```bash
python3 phase5SymmetryCut.py --selftest
python3 generateCnf8.py --selftest
python3 verify.py --mode selftest
```

Deterministically regenerate all 84 CNFs, check `cnfSha256` and manifest completeness, and replay all checked-in `.lrat.gz` certificates via `lratTool check` (`HAS_RAT=0`) in one command:

```bash
python3 verify.py --mode replay --manifest ../verification.json --cert-dir ../certs
```

## Lean 4.36.0 replay benchmark

Five branches were emitted as standalone propositional Lean 4.36.0 files and replayed one job at a time (10 GiB RSS cap, 180 s timeout):

| Branch | LRAT lines | Lean (MiB) | Time (s) | Peak RSS (MiB) | Status |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `001354351:ov1_1020` | 409 | 0.12 | 2.01 | 532.7 | PASS (no axioms) |
| `001354351:ov1_1110` | 413 | 0.12 | 0.81 | 536.6 | PASS (no axioms) |
| `001244821:0012-punc-uns_b00` | 1,529 | 2.78 | 8.64 | 1,914.6 | PASS (no axioms) |
| `003144451:0031-v1-punc-uns_b00` | 7,812 | 11.63 | 32.06 | 5,393.0 | PASS (no axioms) |
| `001254541:0012-nopu-def_b00` | 38,661 | 70.46 | 76.13 | 10,243.0 | `MEM_CAP_EXCEEDED` |

As a rough linear scaling estimate from the 38,661-line file (1.87 KiB of Lean source per LRAT line), the peak branch (763,303 lines) is roughly 1.36 GiB of Lean source and all 84 branches (7,506,542 lines) are roughly 13.4 GiB before elaboration and kernel overhead.

Regenerate with CaDiCaL 3.1.1 (commit `601d873c26b9061c6f35a5a39d59a18ed175010e`) and trim/check with `lratTool`:

```bash
python3 verify.py --mode regen --manifest ../verification.json --cert-dir ../certs
```

Build the manuscript PDF:

```bash
cd finite-geometry/manuscripts/asymmetric-cover-profile-exact-eight
tectonic paper.tex
```

## Certificate storage and verification scope

All 84 compressed pure-RUP certificates (`certs/*.lrat.gz`, 319.33 MB gzip-9 total, largest file `p5_001354351_ov0_003.trim.lrat.gz` at 35.73 MB) and the SHA-256 manifest (`verification.json`) are stored directly in this directory. Every individual `.lrat.gz` file is below GitHub's 100 MB file limit.

FG030 (`AsymmetricCover.lean`) and `asymmetric-cover-profile-exact-seven/` are unmodified.

## Citation

Matches `CITATION.bib`:

```bibtex
@unpublished{anikait2027asymmetricexact8,
  author = {Dabru, Anikait},
  title  = {A hybrid verification of $D(8,2)=23$ for radius-two binary asymmetric covering codes},
  year   = {2027},
  note   = {Follow-up to FG030 and exact-seven using Lean 4.36.0 reduction and pure-RUP LRAT verification}
}
```

## AI assistance disclosure

AI assistance helped design stabilizer-restricted symmetry reductions, write Python/C++/Lean code, and draft documentation. Lean theorems listed above were checked directly by the Lean 4.36.0 kernel. Pure-RUP LRAT counts were checked by `lratTool.cpp`.
