"""Emit the sorted line/signature data chunks used in the Lean certificate.

The sorted order and integer signatures are independently verified in Lean;
the program's output is only a proposed certificate.
"""
from pathlib import Path

lines = [(a,b,a^b) for a in range(1,128) for b in range(a+1,128) if a^b>b]
source = [tuple(map(int,row.split())) for row in Path(__file__).with_name("witness.txt").read_text().splitlines()]

def base_three_signature(line):
    value=0
    for r in source:
        value=value*3+(0 if line==r else 1 if set(line)&set(r) else 2)
    return value

pairs=sorted((base_three_signature(line),line) for line in lines)
assert len(pairs)==len({v for v,l in pairs})==2667
for i in range(0,len(pairs),64):
    entries=["(("+",".join(map(str,l))+"),"+str(v)+")" for v,l in pairs[i:i+64]]
    print(f"def cert{i//64:02} : List (Line × ℕ) :=\n  ["+",\n   ".join(", ".join(entries[j:j+3]) for j in range(0,len(entries),3))+"]\n")
