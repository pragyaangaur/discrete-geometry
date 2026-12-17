# The convex hull of six connected segments of arbitrary prescribed lengths in space

Paper 059 gives a proposed computer-assisted proof of Gori’s Conjecture 1.9 for six segments in three dimensions, with no restrictions on their positive lengths. It depends on [Paper 058](../six-segment-cuts/paper.pdf) and its prerequisites. Independent mathematical and literature review remain pending. Larger numbers of segments and other dimensions are outside this result.

Run both checks from this directory with Python assertions enabled.

```sh
python3 ../six-segment-cuts/verify.py
python3 verify.py
```

The first uses integer certificates to isolate 118 forms. The second reads that exact list and checks coefficient bounds after subtracting 83 weighted squares in total. The file `squares.json` contains a mode and a list of quadruples per form as specified in the paper. The order matches the zero-based indices of `../six-segment-cuts/remaining.json`. Both scripts use the standard library.

Build with `tectonic paper.tex`. [Item20Pfaffian.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20Pfaffian.lean) proves the final scalar bound with explicit normal form and polynomial hypotheses. It does not formalize the full geometric theorem or the external certificates.

## Second route

Run `python3 direct.py` after the two checks above. This reconstructs the face lists using Prüfer words and disk replacements and compares the full arrays with Paper 058. It checks signed permutation coverage by direct sign enumeration and applies the invariant bound to all 1,382 classes. Only three need weighted squares. It shares the polynomial checker and the doubled-coefficient exclusion with the first route. The two routes have different input lists and square counts.

Section 8 of [Paper 147](../final-array/paper.pdf) gives a shorter route to the six-step result at fixed weights. It retains the linear certificates and the invariant tests, removing the need for a shorter segment comparison. The [independent checker](../../scripts/check_six_direct.py) runs from the repository root with `python3 -B scripts/check_six_direct.py` and python-flint.
