"""Check finite geometry manuscript, and Lean axiom-report accounting."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
programme = root / "finite-geometry"
record = json.loads((programme / "verification.json").read_text())
contributions = sorted({m["contribution"] for m in record["manuscripts"]})
assert len(contributions) == 23 and set(contributions) <= set(range(1,44)) - {30}
axiom_source = root / "lean/DiscreteGeometry/FiniteGeometryAxioms.lean"
axioms = re.findall(r"^#print axioms\s+(\S+)", axiom_source.read_text(), re.M)
assert len(axioms) == len(set(axioms)) == record["axiom_reports"]
index = (programme / "MANUSCRIPTS.md").read_text()
ids = set()
for manuscript in record["manuscripts"]:
    assert manuscript["id"] not in ids
    ids.add(manuscript["id"])
    assert manuscript["contribution"] in contributions
    assert manuscript["id"] in index and manuscript["paper"] in index
    pdf = programme / manuscript["paper"]
    assert hashlib.sha256(pdf.read_bytes()).hexdigest() == manuscript["sha256"]
    assert manuscript["principal_declarations"]
    assert set(manuscript["principal_declarations"]) <= set(axioms)
    if "--pages" in sys.argv:
        info = subprocess.check_output(["pdfinfo", str(pdf)], text=True)
        assert int(re.search(r"^Pages:\s+(\d+)", info, re.M).group(1)) == manuscript["pages"]
print(f"{len(contributions)} represented contributions, {len(ids)} manuscripts, "
      f"{sum(m['pages'] for m in record['manuscripts'])} pages, {len(axioms)} axiom requests")
