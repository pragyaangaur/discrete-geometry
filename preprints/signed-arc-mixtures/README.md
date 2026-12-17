# Signed arc mixtures and quadratic certificates for seven spatial segments

Paper 138 excludes 539 ternary classes and 34 additional doubled pairs. The general spatial comparison remains open.

Run the following commands from the repository root with Python assertions enabled.

```sh
python3 -B preprints/seven-spatial-cuts/verify.py
python3 -B preprints/strict-spatial-cuts/verify.py
python3 -B preprints/signed-arc-mixtures/verify.py
```

The first checker needs a C++17 compiler. The supplementary checker uses standard Python and the quadratic routine from Paper 137. Compile the paper here with `tectonic paper.tex`.

The arrays in `additional.json.gz` follow Paper 136 in zero-based order. An entry in `ternary` gives pairs of positive integer weights and signed orders on labels 1 through 7. For `doubled`, a non-null entry gives the quadratic triples of Paper 137. Null means no new proof here. To obtain surviving doubled indices require null in both Paper 137 and this file. For ternary indices use null in this file alone.

[Item20ArcMixtures.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20ArcMixtures.lean) proves the weighted evaluation, comparison and endpoint lemma. The geometry and computations await independent review.
