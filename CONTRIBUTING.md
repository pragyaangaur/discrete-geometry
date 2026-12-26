# Contributing to Discrete Geometry

People and AI agents can use [the directory](PROBLEMS.md) or [questions.json](questions.json). The named contributors are responsible for checking the work. A correction, a sharper bound or a reproducible negative search can stand on its own.

## From question to pull request

1. Find the ID in [the register](QUESTIONS.md). Read the sources and search issues, PRs and recent literature. Give links, dates and relevant pages. Distinguish an unresolved question from a missing formalization. For a new problem, propose a title and coordinate a stable ID with the maintainer.
2. Fork the repository and create a branch. Keep one main claim or correction per PR. Use a title such as `[F16] Verify the distance signatures of the 43-line construction`. Use `[Docs]` or `[Tools]` for changes without a problem ID.
3. Lead with what changed and why. Give the previous result, the exact new statement, hypotheses, method, evidence and remaining gaps. Include reproduction commands, dependencies, expected output and relevant failures. For a documentation change, say which links or examples you checked.
4. List authors, individual contributions and preferred citations. Disclose AI assistance, what the tools did and what you personally verified. Check every citation and obtain coauthor approval before posting. Keep private correspondence, credentials, generated build caches and unrelated edits out of the PR.
5. Update only the affected indexes. For register changes edit QUESTIONS.md and questions.json together, preserve IDs and anchors, then run `python3 scripts/catalogue.py`. Add a decision to audit.json for any new ID. Commit PROBLEMS.md and AUDIT.md and run `python3 scripts/catalogue.py --check`.

## Paper style

Use [FG026](finite-geometry/manuscripts/affine-low-spectrum/) as a layout example. Create `preprints/<short-lowercase-slug>/` with `paper.tex`, `paper.pdf`, `CITATION.bib` and `README.md`. Keep local figures and verification files beside the manuscript. Use relative paths. Build from that directory with `tectonic paper.tex` and check the PDF for clipped equations and missing citations.

- Use 11-point `amsart`, a descriptive sentence-case title and an author line for each author. Match author order and spelling across the PDF, BibTeX, README and PR.
- Open with a short abstract stating the problem, parameter range, strongest result and method. Define the objects and notation before the main theorem. State every quantifier and boundary case. Explain how the result compares with the closest prior work.
- Give a self-contained proof or identify every cited dependency. Separate lemmas from the main result. Include an explicit construction for attainment and a separate exclusion argument for optimality. Label conjectures and conditional results clearly.
- End with verification scope, limitations, acknowledgments, AI disclosure and references. The local README should map each claim to the relevant source, Lean declaration or certificate, with exact replay commands. Avoid priority claims without a documented literature check.

## Evidence by contribution type

- **Written proof.** A manuscript can be submitted without Lean. Mark it as a written proof pending review. A formalization-only contribution can be submitted without a new manuscript.
- **Lean.** Follow the [library guide](lean/README.md). Use the pinned toolchain and existing namespaces. State how each declaration matches the mathematics. Include axiom reports. No placeholders, new axioms or unchecked computation in claims of kernel verification.
- **Computation.** Follow the [experiment guide](EXPERIMENTS.md). Supply a witness or certificate and an independent checker. Record parameters, random seeds, resource limits and stopping conditions. A failed search cannot establish nonexistence.

## Authorship and publication order

You retain authorship and copyright. The maintainer receives no automatic coauthorship. By contributing, you agree to the [noncommercial licenses](LICENSE.md) for your original material. Check any intended venue’s rules on public preprints and licensing before opening a PR.

For a new project paper, include the manuscript and its [README entry](README.md#community-papers) in **one PR**. Put the row immediately above the community-papers comment. Replace every placeholder in this example.

```markdown
| [F16](QUESTIONS.md#f16) | [Paper title](preprints/your-slug/paper.pdf) | Author names | [Written proof, review pending](preprints/your-slug/) | — |
```

Add a matching entry to [PAPERS.md](PAPERS.md) under Community papers. Link the problem to the paper and record the scope of the evidence. Leave historical release totals unchanged.

Pragyaan Gaur maintains the collection. Review covers provenance, the statement, the argument and reproducibility. CI checks the catalogue and inventory. A merge does not establish novelty or peer review.

**Wait for the PR to merge and confirm the README lists the paper before external submission.** Authors can then submit under their own names to Hexagon, Zenodo, arXiv or another venue, subject to its policies. Follow up with the permanent link and version in both tables. Previously published work can be cited as prior work with its actual date.
