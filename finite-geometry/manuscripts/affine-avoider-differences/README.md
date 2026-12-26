# Attainable sizes of binary affine avoiders from differences of flats

FG003 formally verifies the construction reported in Contribution 08, Proposition 08.2, printed p. 46 of the December 23 supplement. The source supplies the construction. The direct dimension proof and kernel-checkable formalization independently verify it without claiming literature priority.

Principal declarations:

- `FiniteGeometry.AffineAvoiders.affine_difference_avoider`
- `FiniteGeometry.AffineAvoiders.exists_avoider_of_difference_size`

The first verifies both avoidance and cardinality for differences of nested affine flats with a common origin. The second realizes all sizes `2^(n-k+2) - 2^j` with `2 ≤ k ≤ n` and `0 ≤ j ≤ n-k+1`. These are attainable sizes; the conclusion does not classify every avoider or prove that particular sizes are second and third minimum.

Run `bash scripts/check_finite_geometry.sh` from the repository root. Research manuscript awaiting independent mathematical and provenance review.
