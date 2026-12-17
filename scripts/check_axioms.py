"""Validate every requested axiom report, including names containing apostrophes."""
import re
import sys
from pathlib import Path
source = Path(sys.argv[1]).read_text()
output = Path(sys.argv[2]).read_text()
expected = re.findall(r"^#print axioms\s+(\S+)", source, re.M)
reports = {}
for name, text in re.findall(r"^'([^\n]+)' depends on axioms: \[([^]]*)\]", output, re.M):
    reports[name] = {a.strip() for a in text.split(',') if a.strip()}
for name in re.findall(r"^'([^\n]+)' does not depend on any axioms", output, re.M):
    reports[name] = set()
missing = set(expected) - reports.keys()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
bad = {n: sorted(a-allowed) for n,a in reports.items() if a-allowed}
if missing or bad:
    raise SystemExit(f'Missing reports: {sorted(missing)}; unexpected axioms: {bad}')
print(f'Checked {len(expected)} requested declarations; only standard axioms.')
