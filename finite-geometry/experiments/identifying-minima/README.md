# Bounded searches for smaller identifying codes

The current witnesses are in FG006 and FG001. These runs support exploration and neither prove nonexistence nor imply optimality.

- `search46.cpp`: alphabet 7, cardinality 46, seeded from the 47-word witness. `./search46 30 1500000 20261226`, 30 completed restarts, best nonzero objective 3, no witness.
- `search_q5.cpp`: alphabet 5, cardinality 22, seeded from the source's 23-word witness. `./search_q5 20 1000000 20261227`, 20 completed restarts, best nonzero objective 5, no witness.
- `identifying_sat.py`: exact hitting-set Boolean formulation with domination clauses, symmetric-difference separation clauses and a cardinality bound. Vertex transitivity permits inclusion of 000. Basic clause subsumption reduces the alphabet-five length-22 instance to 3875 clauses over 125 selection variables. Z3 5.4.1 returned `unknown` (120-second timeout), with no witness and no nonexistence certificate. Invocation `python3 identifying_sat.py 5 22 120000 /tmp/witness.txt`.

For each C++ search, compile the corresponding file with `clang++ -O3 -std=c++17 <file> -o <executable>`. The fixed seeds make the search strategy reproducible. Any future zero-cost output must be independently checked for all vertices before being recorded as a construction.

- `search_q6_33.cpp`: alphabet 6, cardinality 33, seeded from the 34-word witness of FG006 and biased towards repairing violations. `./search_q6_33 25 1500000 20261229`, 25 completed restarts, best nonzero objective 4, no witness.
