"""Cross-check the integer witnesses in Papers 122–125 with the Lean inputs.

Python 3.10+. The default reruns all supporting-plane calculations. Add
--exterior for a second calculation by exterior multiplication (slower).
This does not check the mathematical passage from cones to volume.
"""
import argparse
import ast
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean/DiscreteGeometry/DiscreteGeometry"
PAPERS = ROOT / "preprints"
# Folder, module, step count, dimension, number of supporting tuples, closed.
PATH = "paths-beyond-convex-curves"
LOOP = "closed-polygon-eight"
HIGH = "higher-curve-comparisons"
CASES = [
    (PATH, "Continuous", 94, 6, 56670, False),
    (PATH, "Continuous", 60, 7, 36266, False),
    (LOOP, "LoopEight", 62, 8, 132987, True),
    (HIGH, "Higher", 48, 8, 44740, False),
    (HIGH, "Higher", 45, 9, 75737, False),
    (HIGH, "Higher", 44, 10, 197890, False),
    (HIGH, "Higher", 44, 10, 238442, True),
]


def literal(source, name):
    """Read only the decimal or list literals in the named Lean definition."""
    matches = re.findall(
        rf"^def {name} : [^\n]+? :=\s*(\d+|\[[\d,\s\[\]-]+\])\s*$",
        source, re.MULTILINE,
    )
    if len(matches) != 1:
        raise ValueError(f"Expected one literal definition of {name}")
    return ast.literal_eval(matches[0])


def check_input(folder, module, n, d, count, closed):
    source = (LEAN / f"Item20{module}.lean").read_text()
    prefix = "loop-" if closed and folder == HIGH else ""
    data = PAPERS / folder / f"{prefix}steps{d}.txt"
    steps = [list(map(int, line.split())) for line in data.read_text().splitlines()]
    assert len(steps) == n and all(len(v) == d for v in steps), data
    if closed:
        name, total = ("loop", "closedTotal") if prefix else ("steps", "total")
        ceilings = [1 + isqrt(sum(x*x for x in v)-1) for v in steps]
        assert literal(source, "lengths") == ceilings, data
        assert all(sum(col) == 0 for col in zip(*steps)), data
    else:
        name, total = f"rows{d}", f"total{d}"
    assert literal(source, name) == steps, data
    return n, d, count, literal(source, total)


def run(folder, script, fields=4):
    print(f"Checking {folder}/{script}", flush=True)
    output = subprocess.check_output(
        [sys.executable, "-I", script], cwd=PAPERS / folder, text=True
    )
    print(output, end="", flush=True)
    return [tuple(map(int, line.split())) for line in output.splitlines()
            if len(line.split()) == fields and all(x.isdecimal() for x in line.split())]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exterior", action="store_true")
    args = parser.parse_args()
    expected = [check_input(*case) for case in CASES]
    print("Seven input lists agree with the Lean definitions.", flush=True)
    for folder in (PATH, LOOP, HIGH):
        group = [row for row, case in zip(expected, CASES) if case[0] == folder]
        rows = run(folder, "verify.py")
        if folder == HIGH:
            rows += run(folder, "check_loop.py")
        # The Bareiss programs report dimension first, exterior reports size first.
        rows = [(n, d, count, total) for d, n, count, total in rows]
        assert sorted(rows) == sorted(group), (folder, rows, group)
        if args.exterior:
            rows = run(folder, "exterior.py")
            assert sorted(rows) == sorted(group), (folder, rows, group)
    mesh = run("prescribed-corners", "verify.py", 5)
    source = (LEAN / "Item20Bridges.lean").read_text()
    cases = re.findall(r" : test ([0-9 /()]+) = true", source)
    assert len(cases) == len(mesh) == 6
    for line, row in zip(cases, mesh):
        d, m, _, _, _, c, t, length = line.split()
        a, _, b = length.strip("()").partition("/")
        assert row == (int(d), int(m), int(c), int(t), int(a)//int(b or 1)), line
    print(f"Checked {sum(row[2] for row in expected)} supporting tuples and all cone sums.")


if __name__ == "__main__":
    main()
