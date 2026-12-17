# A trace inequality for three-forms with a simple hyperplane restriction

[Paper 153](paper.pdf) proves the coefficient 1/2 when the restriction to some hyperplane is simple and the squared norm is at most five thirds of the squared comass. [Paper 152](../trace-limit/paper.pdf) shows why a structural hypothesis matters. The result covers two more [disk words](cases.txt). The remaining 36 pairs depend on [ten direct words](remaining.txt) and eight averages.

Run the following with assertions enabled and the neighboring manuscript directories in place.

```sh
python3 certificate.py
python3 disks.py
python3 replay.py
```

The first checks the integer polynomial identity and all 77 matrices by rational elimination. It uses standard Python and Paper 149's blade arithmetic. The others require Python-FLINT. The last also runs Paper 149's independent cross-check. The numerical solver used to find the matrices is unnecessary for verification.

The [Lean file](../../lean/DiscreteGeometry/DiscreteGeometry/Item20Simple.lean) checks five supporting scalar estimates. The reduction, certificates and geometric conclusions await independent review. The general eight-step comparison remains open.
