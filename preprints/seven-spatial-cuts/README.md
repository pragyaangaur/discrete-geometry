# Seven connected segments in space

Paper 136 studies arbitrary positive lengths and connected systems. The geometric argument reduces any maximizing violation to two lists. The lists record unresolved necessary cases. They give no examples of violations.

Run `tectonic paper.tex` to typeset. Run `python3 verify.py` with assertions enabled and a 64-bit Clang or GCC C++17 compiler (`CXX` defaults to `c++`). Only the Python standard library is used. Allow a few hundred megabytes of temporary space. The checker generates the trees and spheres, extracts the signed forms, canonicalizes them and repeats the integer polynomial tests. It compares the full decoded archive to the newly computed data.

* `ternary` uses lexicographic triples from 0 through 6. Subtract one from each digit for the alternating coefficient on the increasing triple.
* `doubled` records a zero-based tree number, the parents of vertices 1 through 7 in order, and oriented faces with labels 0 through 7. Reverse all faces if needed for outward orientation. Step i ends at vertex i+1.
* The temporary file `squares.txt` gives the coordinate (7 for coefficient norm, -1 for unresolved), term count and triples of packed endpoints and multiplicity, one line per signed class. The corresponding coefficient word is in `classes.txt` in the same order.

[Item20SevenCuts.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20SevenCuts.lean) checks the scalar comparison and parts of the geometric algebra. The hull argument and enumeration await independent review.
