# A defect bound for three-forms in eight dimensions and a volume inequality for spatial paths

Paper 149 gives a computer-assisted proof of the convex arc comparison for eight steps of arbitrary positive lengths when the path and its closing edge form a Hamiltonian cycle on a triangulated hull with minimum degree at least four. The determinant theorem works for abstract disk pairs. Section 5 removes the minimum degree restriction for 23,223 of 23,391 unordered nonagon disk pairs with disjoint diagonals. In particular it covers every choice of cycle and closing edge on 35 of the 50 graph types. General eight-step systems remain open. Independent review is pending.

Build with `tectonic paper.tex`. With Python-FLINT installed and assertions enabled, run the following in this directory.

```sh
python3 -B verify.py
python3 -B crosscheck.py
```

The first command includes the 33-variable identities in `frame.py` and checks 1,308 unordered disk pairs through 666 representatives. The second uses ear insertion and direct determinant expansion, reconstructs the binary mixtures recursively and compares all test polynomials with a separate calculation over squared variables. It shares the first checker's list of triples and calls its polynomial routine for the comparison.

The gzip archive maps lexicographic triple words to certificates. Subtract one from each digit for the coefficient. Codes 1 and 2 select the square procedure in degrees nine and twelve. The mean data encode exponent vectors as eight digits with positive integer masses for five times the degree-twelve polynomial. Each mixture row holds a positive integer weight, a signed list of steps 1 through 8 and preorder triples of split position and two coefficients. Skip nodes of size at most two and pad with zeros.

[Item20EightDefect.lean](../../lean/DiscreteGeometry/DiscreteGeometry/Item20EightDefect.lean) checks eight scalar lemmas. The geometric argument, tensor identities and disk certificates are outside Lean.

## Full disk reduction

Run `python3 -B reduction.py` for Section 5. This longer check enumerates all pairs, verifies the boundary restrictions and reconstructs the certificates from [disks.json.gz](disks.json.gz). The entries use the same triple order as above. Each weighted mean certificate now carries its own multiplier. The additional codes are as follows.

- `tree` checks a binary split recursively in the given order.
- `endavg` and `avg` specify signed copies of the two-flip forms of Paper 148 and of other disk words, respectively. Each row gives an integer mass, source word, permutation from target to source, sign mask on the target and overall sign bit.
- `pair` checks the paired link obstruction of Paper 147. For `tail` the checker uses Theorem 7 of that paper, then the indicated polynomial in four sets of variables.
- `limit` selects the coordinate for the weight split and the index for the link derivative. The two tests cover either side of the split.
- `open` marks the [63 retained words](open.txt). Together with 21 dependent averages these account for 168 unordered pairs. The verifier checks this dependency statement. No inequality for the retained words is assumed in the count of 23,215.

[graphs.txt](graphs.txt) records the fifteen graph types that still have conditional pairs. Each line gives the upper triangle of the adjacency matrix in the vertex order described in Section 5. A graph on this list can have many cycles already covered by the comparison.

The Lean lemmas `EightDefect.link_cubic` and `EightDefect.link_lower` check the cubic substitution and the endpoint estimate for the link derivative. The geometric variation and the enumeration remain outside Lean.
