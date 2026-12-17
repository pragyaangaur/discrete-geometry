# A sharp limiting trace bound for three-forms in eight dimensions

[Paper 152](paper.pdf) proves that the limiting coefficient for the cubic defect plus three quarters of the squared trace is 19/32 near simple forms. The error bound is quadratic in the relative distance to a simple form. Theorem 3 gives the optimal limiting coefficient for every nonnegative trace weight, with transitions at 9/16, 9/8 and 7/4. An explicit family with five nonzero coefficients attains the limit. This excludes the proposed coefficient 1/2 even with a vanishing error. It leaves the disk count in [Paper 151](../virtual-block/paper.pdf) unchanged.

Run `python3 check.py` with assertions enabled. The script uses the standard library and the blade arithmetic in [Paper 149](../eight-step-disks/frame.py). The proof also uses the adapted identities in [Paper 150](../axial-trace/paper.pdf).

The [Lean file](../../lean/DiscreteGeometry/DiscreteGeometry/Item20TraceLimit.lean) checks fifteen scalar results. The exterior algebra and geometric argument await independent review.
