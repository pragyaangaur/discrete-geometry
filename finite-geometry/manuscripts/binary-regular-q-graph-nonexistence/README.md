# Nonexistence of a 4-regular binary q-graph in dimension seven

FG017 independently resolves the binary case of the open (7,4) regular q-graph problem in Contribution 18. The refutation is unrestricted.

The mathematical reduction is fully Lean-certified in `FiniteGeometry.QGraphSymmetries`. Specifically, `normalized_ordered_family` proves that every candidate neighbourhood family gives two independent ordered linear forms per nonzero point with all required incidences, after a legitimate invertible linear change of coordinates fixing one incident flag. The actual finite Boolean refutation is computational, independently verified by a RUP-only LRAT certificate. It has not been replayed in the Lean kernel. This is a resolution for q=2; other fields remain open.

## Reproduce the result

Run `python3 verify.py` (standard Python without optimization). It regenerates the exact normalized CNF, verifies the SHA-256 hashes in `verification.json`, and checks the compressed LRAT refutation with an independent, solver-free unit propagation checker. The formula has 51817 variables and 204358 clauses. The trimmed certificate has 871158 RUP additions, deriving the empty clause. All additions in the full certificate were also independently checked (1565380 RUP additions and 285808 deletion lines).

Optional regeneration from the original solver:

```sh
python3 generate_cnf.py 1norm normalized.cnf
cadical --lrat --no-binary normalized.cnf normalized.lrat
python3 check_lrat_rup.py normalized.cnf normalized.lrat
python3 trim_rup.py normalized.lrat normalized-trim.lrat.gz
python3 check_lrat_rup.py normalized.cnf normalized-trim.lrat.gz
```

CaDiCaL returns exit code 20 for UNSAT. The solver and search strategy are not needed for independent verification. The general-order modes of the generator were previously used to test all prime-order symmetry cases; those restrictions are unnecessary for the unrestricted proof. The normalized formula fixes one incident flag and orders each annihilator basis, without imposing any automorphism. Literature priority pending.

An independent model based on Z3 bit-vectors also returned UNSAT under the same valid flag normalization. Run `python3 verify_z3.py 180` with Z3 installed for that optional corroboration.
