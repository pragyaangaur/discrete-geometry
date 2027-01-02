import argparse
import math
import shutil
import subprocess
import sys
import time
from pathlib import Path

N = 8
M = 22
PUNCTURE = [(1, 14), (2, 8), (3, 5), (4, 3), (5, 2)]


class CnfBuilder:
    def __init__(self, numVars):
        self.numVars = numVars
        self.clauses = []

    def newVar(self):
        self.numVars += 1
        return self.numVars

    def addClause(self, lits):
        self.clauses.append(tuple(lits))

    def addAtMost(self, lits, bound):
        m = len(lits)
        if bound < 0:
            self.addClause([])
            return
        if bound >= m:
            return
        if bound == 0:
            for lit in lits:
                self.addClause([-lit])
            return
        rows = [[self.newVar() for _ in range(min(i + 1, bound))] for i in range(m - 1)]
        self.addClause([-lits[0], rows[0][0]])
        for i in range(1, m):
            if i < m - 1:
                self.addClause([-lits[i], rows[i][0]])
                for j in range(min(i, bound)):
                    self.addClause([-rows[i - 1][j], rows[i][j]])
                for j in range(1, min(i + 1, bound)):
                    self.addClause([-lits[i], -rows[i - 1][j - 1], rows[i][j]])
            if i >= bound:
                self.addClause([-lits[i], -rows[i - 1][bound - 1]])

    def addAtLeast(self, lits, bound):
        m = len(lits)
        if bound <= 0:
            return
        if bound > m:
            self.addClause([])
            return
        if bound == m:
            for lit in lits:
                self.addClause([lit])
            return
        rows = [[self.newVar() for _ in range(min(i + 1, bound))] for i in range(m)]
        self.addClause([-rows[0][0], lits[0]])
        for i in range(1, m):
            self.addClause([-rows[i][0], rows[i - 1][0], lits[i]])
            for j in range(1, min(i, bound)):
                self.addClause([-rows[i][j], rows[i - 1][j], rows[i - 1][j - 1]])
                self.addClause([-rows[i][j], rows[i - 1][j], lits[i]])
            if i < bound:
                self.addClause([-rows[i][i], rows[i - 1][i - 1]])
                self.addClause([-rows[i][i], lits[i]])
        self.addClause([rows[m - 1][bound - 1]])

    def addEquals(self, lits, target):
        self.addAtMost(lits, target)
        self.addAtLeast(lits, target)

    def writeDimacs(self, path):
        with open(path, "w", encoding="ascii") as out:
            out.write(f"p cnf {self.numVars} {len(self.clauses)}\n")
            for clause in self.clauses:
                out.write(" ".join(str(lit) for lit in clause) + " 0\n")


def passesProfile(a):
    if a[8] != 1 or sum(a) != M:
        return False
    for i in range(9):
        if a[i] < 0 or a[i] > math.comb(N, i):
            return False
    for r in range(N):
        if sum(a[i] * math.comb(i, r) for i in range(r, min(N, r + 2) + 1)) < math.comb(N, r):
            return False
    for j, minCover in PUNCTURE:
        if sum(a[i] * math.comb(i, j) for i in range(j, N + 1)) < math.comb(N, j) * minCover:
            return False
    return True


def passesExtra(a):
    a7 = a[7]
    if a7 <= 6 and math.comb(8 - a7, 3) > (6 - a7) * a[6] + a[5]:
        return False
    if a7 <= 4 and math.comb(8 - a7, 4) > math.comb(6 - a7, 2) * a[6] + (5 - a7) * a[5] + a[4]:
        return False
    if a[4] >= 3 and a[2] + 3 * a[3] + 6 * a[4] == 28:
        return False
    return True


def enumProfiles():
    raw = []
    tight = []
    for a7 in range(min(8, M - 1) + 1):
        rem6 = M - 1 - a7
        for a6 in range(min(28, rem6) + 1):
            rem5 = rem6 - a6
            for a5 in range(max(0, 56 - 6 * a6 - 21 * a7), rem5 + 1):
                rem4 = rem5 - a5
                for a4 in range(max(0, 70 - 5 * a5 - 15 * a6), rem4 + 1):
                    rem3 = rem4 - a4
                    for a3 in range(max(0, 56 - 4 * a4 - 10 * a5), rem3 + 1):
                        rem2 = rem3 - a3
                        for a2 in range(max(0, 28 - 3 * a3 - 6 * a4), rem2 + 1):
                            rem1 = rem2 - a2
                            for a1 in range(max(0, 8 - 2 * a2 - 3 * a3), min(8, rem1) + 1):
                                a0 = rem1 - a1
                                if a0 <= 1:
                                    a = (a0, a1, a2, a3, a4, a5, a6, a7, 1)
                                    if passesProfile(a):
                                        raw.append(a)
                                        if passesExtra(a):
                                            tight.append(a)
    return raw, tight


def buildProfileCnf(profile):
    builder = CnfBuilder(256)
    for target in range(256):
        tw = target.bit_count()
        builder.addClause([
            w + 1
            for w in range(256)
            if (target & w) == target and w.bit_count() - tw <= 2
        ])
    builder.addClause([256])
    for bitPos in range(8):
        w = 255 ^ (1 << bitPos)
        builder.addClause([w + 1] if bitPos < profile[7] else [-(w + 1)])
    for weight in range(7):
        layerLits = [w + 1 for w in range(256) if w.bit_count() == weight]
        builder.addEquals(layerLits, profile[weight])
    return builder


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cadical", default=None)
    parser.add_argument("--solve-a7", type=int, default=None, help="Solve only profiles with this a7.")
    parser.add_argument("--timeout", type=int, default=60)
    args = parser.parse_args()

    raw, tight = enumProfiles()
    if any(a[7] >= 7 for a in raw):
        raise RuntimeError("Expected a7 <= 6")
    if [a for a in tight if a[7] == 0] != [(0, 0, 1, 2, 4, 4, 10, 0, 1)]:
        raise RuntimeError("Unexpected a7=0 profile list")
    if len([a for a in tight if a[7] == 1]) != 2:
        raise RuntimeError("Expected 2 profiles with a7=1")
    if len([a for a in tight if a[7] == 2]) != 4:
        raise RuntimeError("Expected 4 profiles with a7=2")

    print(f"n={N}, M={M}: {len(raw)} raw profiles, {len(tight)} after w7-overlap + 3-K4 lemma")
    for k in range(7):
        cnt = sum(1 for a in tight if a[7] == k)
        print(f"  a7={k}: {cnt}")

    if args.solve_a7 is None:
        return

    cadical = args.cadical or shutil.which("cadical")
    if cadical is None or not Path(cadical).is_file():
        sys.exit("cadical not found; pass --cadical /path/to/cadical")

    outDir = Path("probe8Out")
    outDir.mkdir(exist_ok=True)
    targets = [a for a in tight if a[7] == args.solve_a7]
    for idx, prof in enumerate(targets):
        tag = "".join(str(x) for x in prof)
        cnfPath = outDir / f"p_{tag}.cnf"
        builder = buildProfileCnf(prof)
        builder.writeDimacs(cnfPath)
        t0 = time.perf_counter()
        try:
            res = subprocess.run([cadical, str(cnfPath)], capture_output=True, text=True, timeout=args.timeout)
            dt = time.perf_counter() - t0
            if res.returncode == 10:
                print(f"[{idx:02d}] {prof} SAT in {dt:.2f}s!")
                (outDir / f"sat_{tag}.out").write_text(res.stdout, encoding="ascii")
                sys.exit(0)
            if res.returncode != 20:
                print(f"[{idx:02d}] {prof} rc={res.returncode} in {dt:.2f}s")
                sys.exit(res.returncode)
            print(f"[{idx:02d}] {prof} UNSAT {dt:6.2f}s  vars={builder.numVars} cls={len(builder.clauses)}")
        except subprocess.TimeoutExpired:
            print(f"[{idx:02d}] {prof} TIMEOUT >{args.timeout}s  vars={builder.numVars} cls={len(builder.clauses)}")


if __name__ == "__main__":
    main()