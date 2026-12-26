# Binary single-insertion covering codes

FG010 independently verifies the source's exact values for lengths 3–5 using a general hitting-set search completeness proof in Lean and a separate string-based checker. It also verifies independently reconstructed codes of sizes 20, 40 and 70 at lengths 6–8. The three larger sizes are upper bounds within this formalization. Contribution 38, printed p. 167, reports exact minima at 6 and 7 and interval 62–70 at 8.

Run `python3 verify.py` to check every target and the three small lower bounds. The full formal statements are `FiniteGeometry.InsertionSearch.minimum3`, `minimum4`, `minimum5`, `exists_code6`, `exists_code7`, `exists_code8`. The checked witnesses are in `witnesses.json`.

The supplementary search programs retain the original SAT, annealing and restricted repair methods. SAT returned unknown for the length-6 and length-7 target sizes; annealing supplied the witnesses. A bounded length-8 size-69 annealing search left two targets uncovered. Exact restricted replacements of two, three and four of the 70 codewords by one fewer codewords found no witness (2415, 54740 and 916895 restricted models). These tests do not exclude other size-69 codes. No novelty claim for source-reported parameter bounds.
