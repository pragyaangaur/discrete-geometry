# A six-axis suffix in a weighted comparison of three-forms

[Paper 154](paper.pdf) rules out a violating maximum for [one more word](cases.txt). The paired link on axes 2 and 3 supplies a mass inequality for a split after axis 1. The remaining 34 of 23,391 disk pairs involve [nine direct comparisons](remaining.txt) and eight averages.

With Python-FLINT (tested with 0.9.0), assertions enabled and the neighboring preprints in place, run

    python3 certificate.py
    python3 replay.py
    python3 disks.py

The first script constructs both determinants and checks the coefficient signs and quadratic bound. The second eliminates one coordinate before forming either determinant and compares the resulting polynomials and all sixteen bounds. The third counts the pairs using the earlier classification and averaging rules.

The [Lean module](../../lean/DiscreteGeometry/DiscreteGeometry/Item20SixSuffix.lean) checks four supporting scalar inequalities. The geometric reduction and exact polynomial computations await independent review. The general eight-step problem remains open.

[Limits of this method and next steps](NEXT.md) gives exact negative determinants for all nine remaining words. Run `python3 obstructions.py` to verify them.
