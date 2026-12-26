"""Independent checker for text LRAT certificates with only RUP additions.

Every learned clause is checked by falsifying its literals and using the
ordered antecedent clauses for unit propagation until contradiction. Clause
deletions are honored. No solver or SAT library is used.
"""
import gzip
from pathlib import Path
import sys


def open_text(path):
    return gzip.open(path,'rt') if str(path).endswith('.gz') else open(path)


def read_cnf(path):
    clauses={}
    nvars=nclauses=None
    with open_text(path) as f:
        for line in f:
            if not line.strip() or line.startswith('c'):continue
            if line.startswith('p'):
                tag,fmt,nvars,nclauses=line.split()
                assert tag=='p' and fmt=='cnf'
                nvars,nclauses=int(nvars),int(nclauses)
                continue
            vals=list(map(int,line.split()))
            assert vals[-1]==0 and all(x!=0 and abs(x)<=nvars for x in vals[:-1])
            clauses[len(clauses)+1]=tuple(vals[:-1])
    assert len(clauses)==nclauses
    return clauses,nvars,nclauses


def rup(clause,hints,clauses,assign,epoch,stamp,nvars):
    def put(lit):
        i=abs(lit);s=1 if lit>0 else -1
        assert 1<=i<=nvars
        if epoch[i]==stamp:
            return assign[i]==s
        epoch[i]=stamp;assign[i]=s
        return True
    for lit in clause:
        if not put(-lit):return True  # tautology
    for hint in hints:
        assert hint>0 and hint in clauses, f'invalid RUP hint {hint}'
        unknown=0;last=0;satisfied=False
        for lit in clauses[hint]:
            i=abs(lit)
            if epoch[i]!=stamp:
                unknown+=1;last=lit
            elif (assign[i]>0)==(lit>0):
                satisfied=True;break
        if satisfied:
            raise AssertionError(f'antecedent {hint} already satisfied')
        if unknown==0:return True
        if unknown!=1:raise AssertionError(f'antecedent {hint} has {unknown} unassigned literals')
        assert put(last)
    return False


def check(cnf,proof):
    clauses,nvars,initial=read_cnf(cnf)
    assign=[0]*(nvars+1);epoch=[0]*(nvars+1)
    stamp=0;adds=0;deletes=0;last_id=initial;empty=False
    with open_text(proof) as f:
        for line_no,line in enumerate(f,1):
            tokens=line.split()
            if not tokens or tokens[0]=='c':continue
            ident=int(tokens[0])
            if tokens[1]=='d':
                vals=list(map(int,tokens[2:]))
                assert vals[-1]==0
                for i in vals[:-1]:
                    assert i in clauses
                    del clauses[i]
                deletes+=1
                continue
            vals=list(map(int,tokens[1:]))
            k=vals.index(0)
            C=tuple(vals[:k]);hints=vals[k+1:-1]
            assert vals[-1]==0 and ident>last_id
            stamp+=1
            try:
                assert rup(C,hints,clauses,assign,epoch,stamp,nvars)
            except AssertionError as e:
                raise AssertionError(f'line {line_no} clause {ident}: {e}') from e
            clauses[ident]=C
            last_id=ident;adds+=1
            if not C:
                empty=True
                break
    assert empty, 'proof did not derive the empty clause'
    print(f'Checked {initial} original clauses, {adds} RUP additions, {deletes} deletion lines; derived empty clause.')


if __name__=='__main__':
    check(Path(sys.argv[1]),Path(sys.argv[2]))
