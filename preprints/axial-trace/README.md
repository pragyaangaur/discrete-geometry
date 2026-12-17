# An axial trace bound for three-forms near a simple form in eight dimensions

[Paper 150](paper.pdf) retains the trace of the seven-form tensor and measures the part away from a direction in the maximizing plane. The estimate applies when the squared coefficient norm is at most seven sixths of the squared comass. It is exact for a vector times an orthogonal two-form in its stated range. For eight-step paths it certifies thirty-six of the 63 words left by [Paper 149](../eight-step-disks/paper.pdf).

The comparison now holds for 23,301 of 23,391 unordered pairs of triangulations of a nonagon with disjoint diagonals. The remaining 90 pairs depend on [27 words](remaining.txt) and 18 averages. General eight-step paths and branching systems remain open. Independent mathematical review is pending.

## Verification

Run these commands in this directory with Python-FLINT, assertions enabled and the adjacent Paper 149 directory present.

```sh
python3 -B blocks.py
python3 -B axis.py
python3 -B replay.py
tectonic paper.tex
```

- [blocks.py](blocks.py) checks the new trace identities in 33 independent variables. It uses the polynomial and Clifford operations from Paper 149.
- [axis.py](axis.py) checks both substitutions for each word in [axes.json](axes.json) and the four paired link substitutions for [three more words](paired.json). The [two-coordinate cases](double.json) use the two indicated axes, followed when needed by the indices for the order split. The last four pairs have contraction differences supported on a star. The [restriction tests](residual.json) list the two axes and the powers of the outside weight sum for the small and large tests. Indices start at zero. Each digit equals one plus the coefficient on the corresponding increasing triple in lexicographic order. The program propagates the previous averaging dependencies and recounts the disk pairs.
- [replay.py](replay.py) uses the separate square-root variable calculation in Paper 149, including its earlier cross-checks. It compares all coefficients after binomial expansion and counts pairs by ear insertion.

For the underlying finite reduction, run `python3 -B reduction.py` in [Paper 149](../eight-step-disks/). The [Lean file](../../lean/DiscreteGeometry/DiscreteGeometry/Item20Axis.lean) checks twenty-three scalar steps. The complete trace argument and disk enumeration remain outside Lean.
