"""Compare two yes/no answers for every single polycube of each size.

A: its hull volume is the largest one for that n and d (found by listing, not assumed).
B: it satisfies the tree criterion of Theorem 1 of Paper 008.

Usage: python3 run.py [--full] [--self-test] [--direct] [--workers N]
Default: d = 3 to n = 10 and d = 4 to n = 8.  --full: d = 3 to n = 12 and d = 4 to n = 10.
--self-test damages one condition of the criterion at a time and requires a disagreement.
--direct also recomputes every volume from scratch with the routine of independent-counts.
Needs a C compiler (set CC to choose one; default gcc).
"""
import argparse
import os
import subprocess
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARTS = 200
# (BREAK value, what is damaged, d, n of a size where that must show)
DAMAGE = [(1, "balance ignored", 3, 5), (2, "branching colours allowed", 3, 8),
          (3, "backward steps allowed", 3, 6), (4, "cycles ignored", 3, 6),
          (5, "only 2-cycles noticed", 3, 7), (6, "only 2- and 3-cycles noticed", 4, 9),
          (7, "no arrows allowed (too strict)", 3, 5)]


def expected():
    table = {}
    for line in (HERE.parent / "independent-counts" / "counts.txt").read_text().splitlines():
        if line and not line.startswith("#"):
            d, n, shapes, volume, classes = line.split()
            table[int(d), int(n)] = int(shapes), Fraction(volume), int(classes)
    return table


def build(folder, d, damage=0, direct=False):
    program = str(Path(folder) / f"classify{d}-{damage}.exe")
    subprocess.run([os.environ.get("CC", "gcc"), "-O3", f"-DD={d}", f"-DBREAK={damage}",
                    *(["-DDIRECT"] if direct else []), "-o", program,
                    str(HERE / "classify.c"), str(HERE / "criterion.c")], check=True)
    return program


def classify(program, d, n, workers):
    """Return shapes, maximum volume, classes, and the four counts with examples."""
    def part(k):
        out = subprocess.run([program, str(n), str(k), str(PARTS)],
                             capture_output=True, text=True, check=True).stdout.splitlines()
        rows = [line.split() for line in out[1:]]
        return ([int(x) for x in out[0].split()],
                [(int(v), int(b), int(c), cells) for v, b, c, cells in rows])
    with ThreadPoolExecutor(workers) as pool:
        parts = list(pool.map(part, range(PARTS if n > 5 else 1)))
    best = max(v for _, rows in parts for v, *_ in rows)
    answers, examples = Counter(), {}
    for _, rows in parts:
        for v, b, c, cells in rows:
            key = v == best, b == 1
            answers[key] += c
            examples.setdefault(key, cells)
    shapes = sum(head[0] for head, _ in parts)
    if shapes != sum(answers.values()):
        raise SystemExit("some shapes were not classified")
    stabilisers = sum(head[1] for head, rows in parts if rows and max(r[0] for r in rows) == best)
    classes = Fraction(stabilisers, 2 ** d * factorial(d))
    return (shapes, Fraction(best, factorial(d)), classes), answers, examples


def show(answers, examples):
    for key, text in (((True, False), "maximum volume but criterion fails"),
                      ((False, True), "criterion holds but volume is not maximum")):
        if answers[key]:
            print(f"    {answers[key]} shapes: {text}, e.g. {examples[key]}", flush=True)


def self_test(folder, workers):
    missed = 0
    with ThreadPoolExecutor(workers) as pool:
        programs = list(pool.map(lambda row: build(folder, row[2], row[0]), DAMAGE))
    for (_, text, d, n), program in zip(DAMAGE, programs):
        _, answers, examples = classify(program, d, n, workers)
        found = answers[True, False] + answers[False, True]
        missed += not found
        print(f"damaged criterion ({text}) d={d} n={n} differ={found} "
              f"{'detected' if found else 'NOT DETECTED'}", flush=True)
        show(answers, examples)
    print(f"{missed} damaged criteria not detected")
    return missed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--direct", action="store_true")
    parser.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) * 3 // 4))
    args = parser.parse_args()
    known, differ, bad = expected(), 0, 0
    with tempfile.TemporaryDirectory() as folder:
        if args.self_test:
            raise SystemExit(self_test(folder, args.workers) > 0)
        for d, last in ((3, 12), (4, 10)) if args.full else ((3, 10), (4, 8)):
            program = build(folder, d, direct=args.direct)
            for n in range(1, last + 1):
                start = time.time()
                totals, answers, examples = classify(program, d, n, args.workers)
                wrong = answers[True, False] + answers[False, True]
                differ += wrong
                bad += totals != known[d, n]
                print(f"d={d} n={n:2d} shapes={totals[0]} both_yes={answers[True, True]} "
                      f"both_no={answers[False, False]} differ={wrong} "
                      f"{'' if totals == known[d, n] else 'TOTALS DO NOT MATCH counts.txt '}"
                      f"({time.time() - start:.0f}s)", flush=True)
                show(answers, examples)
    print(f"{differ} shapes where the two answers differ, {bad} sizes not matching counts.txt")
    raise SystemExit(differ + bad > 0)


if __name__ == "__main__":
    main()
