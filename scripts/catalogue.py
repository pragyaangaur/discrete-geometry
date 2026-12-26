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
         "**[Likely open families](AUDIT.md#likely-open)** · [F11 and F20](RESIDUALS.md) · [All decisions](AUDIT.md)", "",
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

# Keep historical IDs addressable even when the live shortlist changes.
audit = json.loads((root/'audit.json').read_text())
if set(audit) != ids:
    raise ValueError('Include one audit decision for every register ID')
labels = {'O':'Likely open', '?':'Status uncertain', 'D':'Grouped with another entry',
          'B':'Composite overview', 'P':'Proposed answer or refutation',
          'R':'Prior result', 'V':'Verification task'}
report = ['# Which questions remain open?', '',
          'Literature screen · 26 December 2026 · [Full register](QUESTIONS.md) · [Decisions and search terms](audit.json)', '',
          'Count one family per distinct mathematical objective. A yes/no milestone and its optimization problem share a count. Separate feasible classes count separately, including curves and branching connected sets. Composite rows and narrower versions of another target add zero. Some rows contain several parameters or subsidiary questions.', '',
          'Likely open means the identified residual question survived this search. It is a working judgment, not proof of absence. Searches used public web and arXiv results, including abstracts, alongside the source register and manuscript claims. Related sources give context or partial results. They need not explicitly assert openness. Coverage varies by topic. We did not independently referee the manuscripts or check every cited proof.', '',
          'Uncertain cases are excluded. We also set aside claimed solutions pending review, prior results, counterexamples and tasks that only request verification. A proof gap could reopen a target. Follow each ID for the original question, provenance and local evidence.', '',
          '### Second pass on the 20 uncertain entries', '',
          'Of the original 20, 19 now contribute one narrowed question each. F19 has a matching diameter table. The [final checks on F11 and F20](RESIDUALS.md) isolate the extension and identity problems that remain. The other 95 decisions carry over from the first pass.', '',
          'The judgments below apply to the narrower questions stated here. In particular, F26 counts degree six and F40 counts length nine. Section and page references refer to the 23 December supplement described in the [register](QUESTIONS.md#finite-geometry-and-codes). Search terms are recorded by ID in audit.json.', '',
          '| Decision | Rows |','|---|---:|']
if any(r['status'] not in labels for r in audit.values()):
    raise ValueError('Unknown audit decision')
for code,label in labels.items():
    report.append(f'| [{label}](#{label.lower().replace(" ","-")}) | {sum(r["status"]==code for r in audit.values())} |')
for code,label in labels.items():
    if not any(r['status'] == code for r in audit.values()):
        report.extend(['', '## '+label, '', 'No entries currently in this category.'])
        continue
    report.extend(['', '## '+label, '', '| ID | Assessment | Related literature |','|---|---|---|'])
    for key,r in sorted(audit.items()):
        if r['status']!=code:
            continue
        group = r['group']
        if group not in ids or audit[group]['group']!=group or (group!=key)!=(code=='D'):
            raise ValueError(key)
        note = r['reason'].replace('|',r'\|')
        if group!=key:
            note = f'[{group}](QUESTIONS.md#{group.lower()}) · '+note
        link = r['related_source']
        ref = f'[Source]({link})' if link else 'See register'
        for index, url in enumerate(r.get('additional_sources', []), 2):
            ref += f' · [Source {index}]({url})'
        report.append(f'| [{key}](QUESTIONS.md#{key.lower()}) | {note} | {ref} |')
report.extend(['','## Corrections','','Open an issue with the ID, exact statement, source link, theorem or page and the hypotheses that match. Update audit.json and regenerate both directories when changing a decision.',''])
path=root/'AUDIT.md'
if '--check' in sys.argv:
    if path.read_text()!='\n'.join(report):
        raise SystemExit('Regenerate AUDIT.md')
else:
    path.write_text('\n'.join(report))
