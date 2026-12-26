"""Regenerate the normalized unrestricted CNF and check its bundled proof."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from check_lrat_rup import check

ROOT=Path(__file__).resolve().parent


def digest(path):
    result=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''):
            result.update(block)
    return result.hexdigest()


def main():
    data=json.loads((ROOT/'verification.json').read_text())
    proof=ROOT/'normalized.lrat.gz'
    assert digest(proof)==data['certificate_sha256']
    with tempfile.TemporaryDirectory(prefix='qgraph-certificate-') as tmp:
        cnf=Path(tmp)/'normalized.cnf'
        subprocess.run([sys.executable,str(ROOT/'generate_cnf.py'),'1norm',str(cnf)],check=True, stdout=subprocess.DEVNULL)
        assert digest(cnf)==data['cnf_sha256']
        print(f"Regenerated {data['variables']} variables and {data['original_clauses']} clauses; both SHA-256 hashes match.")
        check(cnf,proof)


if __name__=='__main__':
    main()
