"""Trim a RUP-only LRAT refutation backwards from its empty clause.
All deletions are omitted; retaining additional clauses preserves validity.
The resulting stream is checked separately.
"""
import sys,gzip
from pathlib import Path


def reverse_lines(path,chunk=1<<20):
    with open(path,'rb') as f:
        pos=f.seek(0,2);carry=b''
        while pos:
            count=min(chunk,pos);pos-=count
            f.seek(pos)
            parts=(f.read(count)+carry).split(b'\n')
            carry=parts[0]
            for line in reversed(parts[1:]):
                if line:yield line
        if carry:yield carry


def main():
    source=Path(sys.argv[1]);out=Path(sys.argv[2]);tmp=out.with_suffix('.reverse')
    needed=set();kept=0;root=None
    with tmp.open('wb') as f:
        for line in reverse_lines(source):
            prefix,indent,rest=line.partition(b' ')
            if not prefix or not prefix.isdigit() or rest.startswith(b'd '):continue
            num=int(prefix)
            if root is None:
                if not rest.startswith(b'0 '):continue
                root=num;needed.add(num)
            if num not in needed:continue
            vals=list(map(int,rest.split()))
            split=vals.index(0)
            hints=vals[split+1:-1]
            assert vals[-1]==0 and all(h>0 and h<num for h in hints)
            needed.remove(num)
            needed.update(hints)
            f.write(line+b'\n');kept+=1
    assert root is not None
    with out.open('wb') as raw,gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=6) as f:
        for line in reverse_lines(tmp):f.write(line+b'\n')
    tmp.unlink()
    print('empty clause',root,'retained additions',kept,'original clauses used',len(needed),'compressed bytes',out.stat().st_size)


if __name__=='__main__':
    main()
