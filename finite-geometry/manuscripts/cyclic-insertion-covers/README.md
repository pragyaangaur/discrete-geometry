# Small cyclic single-insertion covering words

FG011 independently reconstructs five source-reported small cyclic cover optima and verifies all five witnesses in Lean with a literal modular-window and deletion model. The first two binary minima also have full kernel-checked lower bounds. The other three lower bounds are independently exhaustively computed.

Run the literal tuple checker with `python3 verify.py`. To reproduce the search from scratch, compile the supplied C++17 program and run it with arguments alphabet size, window length, minimum search length and maximum search length:

```sh
c++ -O3 -std=c++17 cyclic_covers.cpp -o /tmp/cyclic-covers
for n in 3 4 5 6; do /tmp/cyclic-covers 2 "$n" "$((2*n))" 28; done
/tmp/cyclic-covers 3 3 9 15
```

The normalized search starts at qn because each of the q constant targets requires a disjoint run of n equal symbols. Rotation then allows fixing the first n positions to zero. Source values from Contribution 39, printed page 168, retain attribution.
