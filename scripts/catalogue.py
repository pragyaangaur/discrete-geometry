"""Build the GitHub directory from questions.json and check its evidence links."""
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
data = json.loads((root / "questions.json").read_text())
proofs = json.loads((root / "lean/theorems.json").read_text())
source = (root / "QUESTIONS.md").read_text()
ids = set()
lines = ["# Open problems and research tasks", "",
         "Choose an ID for the full entry or follow a paper number to its PDF. "
         "The lists overlap and include settled questions and verification tasks. "
         "An entry without a paper needs an independent status check.", "",
         "[Contribute](CONTRIBUTING.md) · [Full register](QUESTIONS.md) · [JSON](questions.json)", ""]
for group, title in [('convex_hulls','Convex hulls'),('finite_geometry','Finite geometry and codes'),('subquestions','Detailed claims and proof checks')]:
    lines.extend(['## '+title, '', '| ID | Topic or question | Papers | Discussion |','|---|---|---|---|'])
    for item in data[group]:
        key = item['id']
        if key in ids or not re.fullmatch('[A-Z][A-Z0-9-]+',key):
            raise ValueError(key)
        ids.add(key)
        marker = f'<a id="{key.lower()}"></a>'
        if source.count(marker)!=1 or item['question'].strip() not in source:
            raise ValueError(f'Check {key} in QUESTIONS.md')
        refs = []
        for number in item['papers']:
            path = proofs[number]['paper']
            if not (root/path).is_file():
                raise ValueError(path)
            refs.append(f'[{number}]({path})')
        topic = item.get('topic',item['question']).replace('|',r'\|')
        papers = ', '.join(refs) or '—'
        url = 'https://github.com/pragyaangaur/discrete-geometry/issues?q=in%3Atitle+'+key
        lines.append(f'| [{key}](QUESTIONS.md#{key.lower()}) | {topic} | {papers} | [Search]({url}) |')
    lines.append('')
target = root/'PROBLEMS.md'
text = '\n'.join(lines)
if '--check' in sys.argv:
    if target.read_text()!=text:
        raise SystemExit('Regenerate with python3 scripts/catalogue.py')
else:
    target.write_text(text)
print(len(ids),'entries checked')
