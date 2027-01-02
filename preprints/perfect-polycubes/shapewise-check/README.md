# Shape-by-shape check of the tree criterion

This is a finite check of Theorem 1 of [Paper 008](../paper.pdf), for question [K01](../../../QUESTIONS.md#k01). The [earlier recount](../independent-counts/) compared only totals, so two opposite errors could in principle have cancelled. Here every single polycube gets two separate yes/no answers:

- **A, by volume.** Is its convex hull volume the largest among all polycubes with the same n and d?
- **B, by the criterion.** Is its adjacency graph a tree, with edge counts per axis differing by at most one (zeros included), each axis monotone along one path, and no directed cycle among the axes?

**Result.** A and B agree for all 825,563,961 polycubes with d = 3, n ≤ 12 and d = 4, n ≤ 10. Shapes are counted up to translation. There are no exceptions in either direction. The counts for each size are in [results.txt](results.txt).

## Run

From this directory, with Python 3.9 or later (standard library only) and a C compiler:

```sh
python3 -B run.py               # d = 3 to n = 10, d = 4 to n = 8
python3 -B run.py --full        # d = 3 to n = 12, d = 4 to n = 10
python3 -B run.py --self-test   # damaged criteria must be detected
```

The first two should end with `0 shapes where the two answers differ, 0 sizes not matching counts.txt`, the third with `0 damaged criteria not detected`. With 12 workers on a 16-thread machine they took about 13 seconds, 5.5 minutes and 20 seconds. If A and B ever differ, the number of such shapes and one example are printed. Set `CC` to choose a compiler other than `gcc`. There is no random choice and no time limit.

## How the two answers are kept apart

- [criterion.c](criterion.c) answers B. It sees only the cell coordinates and contains no volume computation.
- [classify.c](classify.c) lists the shapes and computes the volumes for A. It calls the criterion but uses its answer only to choose a column in the output table. The listing method and the volume routines are those of [enumerate.c](../independent-counts/enumerate.c).
- [run.py](run.py) finds the largest volume that occurs for each n and d, and only then compares A with B. The maximum is not taken from a formula or from the paper.

It also compares the number of shapes, the largest volume and the number of classes with the [earlier table](../independent-counts/counts.txt).

To save time, the volume of a shape is found from the hull of its first n − 1 cells by adding one exact integer term for each facet that the last cell lies outside. `--direct` also recomputes every volume from scratch with the earlier routine and stops at any difference. With `--full --direct` there was no difference in any of the 825,563,961 shapes.

## Does the self-test mean anything?

A check that always says "0 differences" would be worthless. `--self-test` therefore damages the criterion in seven ways, one at a time, and each must produce differences.

| Damage | d, n | Shapes where A and B differ |
|---|---|--:|
| Balance ignored | 3, 5 | 138 |
| An axis may branch instead of lying on one path | 3, 8 | 5184 |
| An axis may step backwards | 3, 6 | 336 |
| Directed cycles ignored | 3, 6 | 192 |
| Only cycles of length 2 noticed | 3, 7 | 16 |
| Only cycles of length 2 and 3 noticed | 4, 9 | 96 |
| Too strict: no arrows allowed at all | 3, 5 | 120 |

The sixth row shows that the sizes covered here do exercise cycles of length 4.

There is no row for the tree condition. The theorem asks for some spanning tree with the listed properties, while B asks for the adjacency graph itself to be a tree. These agree. Suppose a spanning tree has every axis monotone and two cells differ by one unit step. Along the tree path between them, steps along the same axis never cancel, so the path has exactly one step. Every adjacency is therefore already a tree edge.

## Limits

This is evidence for the listed sizes only. It does not prove the theorem or test larger n or d. The identity vol(conv C + [0,1]^d) = Σ_J vol(conv C_J), summed over coordinate projections, is used, not reproved. The listing and the from-scratch volume routine are shared with the earlier recount, so this is not a second independent test of those parts.

## Credit

Contributed by Nishchay Singh. Pragyaan Gaur suggested the shape-by-shape comparison in the review of the earlier recount. Claude (Anthropic), working in Claude Code, wrote the code and text and ran the checks.
