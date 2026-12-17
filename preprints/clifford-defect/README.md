# A Clifford algebra bound for three-forms in seven dimensions and the convex arc comparison

[Paper 145](paper.pdf) proves a defect inequality for the squared comass of a three-form in dimension seven. The two polynomial tests exclude 1,297 of the 1,470 classes from Paper 144. The remaining 259 tree and sphere pairs represent 173 classes. The comparison remains open.

Run `python3 -B verify.py` in this directory in the full collection with assertions enabled. Only the standard library is required. The normal form check in normalcheck.py compares both identities in 20 formal variables. The verifier then reads the words from Paper 136 and the incidence list from Paper 144. It expands all certificates directly in square roots of weights and verifies 2,158 square subtractions.

The rows of tests.json.gz give a ternary index and a test number, 1 for degree nine and 2 for degree twelve. The rows of remaining.json.gz retain the original incidence and ternary indices.

[Item20CliffordDefect.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20CliffordDefect.lean) checks scalar implications and identities. The geometric reduction, Clifford algebra and enumeration remain outside the formalization.
