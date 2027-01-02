import argparse
import concurrent.futures
import itertools
import json
import math
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

repoScripts = Path(__file__).resolve().parent
sys.path.insert(0, str(repoScripts))
import solve8

_cadicalFound = shutil.which("cadical")
cadicalBin = Path(_cadicalFound) if _cadicalFound else None
lratSrc = repoScripts / "lratTool.cpp"
workDir = Path(tempfile.gettempdir()) / "exact8_phase5"
lratBin = repoScripts / "lratTool"

topSixTags = {
    "001354351",
    "001264441",
    "001264351",
    "001256341",
    "001345351",
    "001345441",
}


def permuteMask(mask, perm):
    out = 0
    for i in range(8):
        if (mask >> i) & 1:
            out |= 1 << perm[i]
    return out


def computeStabilizer(fixedSet):
    fixedFrozen = frozenset(fixedSet)
    stab = []
    for perm in itertools.permutations(range(8)):
        mapped = frozenset(permuteMask(m, perm) for m in fixedFrozen)
        if mapped == fixedFrozen:
            stab.append(perm)
    return stab


def atomBlocks(fixedMasks):
    groups = {}
    for i in range(8):
        sig = tuple((m >> i) & 1 for m in fixedMasks)
        groups.setdefault(sig, []).append(i)
    return [sorted(v) for _, v in sorted(groups.items())]


def swappableBlockPairs(blocks, stab):
    blockSets = [frozenset(b) for b in blocks]
    pairs = []
    used = set()
    for i in range(len(blocks)):
        if i in used or len(blocks[i]) == 0:
            continue
        for j in range(i + 1, len(blocks)):
            if j in used or len(blocks[j]) != len(blocks[i]):
                continue
            for perm in stab:
                imgI = frozenset(perm[x] for x in blocks[i])
                imgJ = frozenset(perm[x] for x in blocks[j])
                if imgI == blockSets[j] and imgJ == blockSets[i]:
                    otherFixed = all(
                        frozenset(perm[x] for x in blocks[k]) == blockSets[k]
                        for k in range(len(blocks))
                        if k != i and k != j
                    )
                    if otherFixed:
                        pairs.append((i, j))
                        used.add(i)
                        used.add(j)
                        break
            if i in used:
                break
    return pairs


def w7Lit(bitIdx):
    return (255 ^ (1 << bitIdx)) + 1


def w7SortClauses(blocks, swapPairs):
    clauses = []
    for blk in blocks:
        for a, b in zip(blk, blk[1:]):
            clauses.append((-w7Lit(b), w7Lit(a)))
    for bi, bj in swapPairs:
        for a, b in zip(blocks[bi], blocks[bj]):
            clauses.append((-w7Lit(b), w7Lit(a)))
    return clauses


def satisfiesW7Sort(missingSet, blocks, swapPairs):
    for blk in blocks:
        vals = [1 if i in missingSet else 0 for i in blk]
        if vals != sorted(vals, reverse=True):
            return False
    for bi, bj in swapPairs:
        sumI = sum(1 for i in blocks[bi] if i in missingSet)
        sumJ = sum(1 for i in blocks[bj] if i in missingSet)
        if sumI < sumJ:
            return False
    return True


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def verifyBranchSoundness(branchName, fixedMasks, a7):
    stab = computeStabilizer(fixedMasks)
    require(len(stab) >= 1, f"{branchName}: empty stabilizer")
    blocks = atomBlocks(fixedMasks)
    swapPairs = swappableBlockPairs(blocks, stab)

    for perm in stab:
        mapped = frozenset(permuteMask(m, perm) for m in fixedMasks)
        require(mapped == frozenset(fixedMasks), f"{branchName}: bad stabilizer element")

    totalSubsets = math.comb(8, a7)
    checked = 0
    for comb in itertools.combinations(range(8), a7):
        s = frozenset(comb)
        found = False
        for perm in stab:
            mapped = frozenset(perm[i] for i in s)
            if satisfiesW7Sort(mapped, blocks, swapPairs):
                found = True
                break
        if not found:
            raise AssertionError(
                f"{branchName}: missing-set {sorted(s)} has no canonical image in Stab(F)!"
            )
        checked += 1
    require(checked == totalSubsets, f"{branchName}: checked {checked} != {totalSubsets}")
    clauses = w7SortClauses(blocks, swapPairs)
    return {
        "branch": branchName,
        "fixedMasks": list(fixedMasks),
        "stabOrder": len(stab),
        "blocks": blocks,
        "swapPairs": swapPairs,
        "sortClauses": len(clauses),
        "checkedSubsets": checked,
    }


def canonicalV2Reps(v1, blocks):
    all3 = [sum(1 << i for i in c) for c in itertools.combinations(range(8), 3)]
    reps = {}
    for v2 in all3:
        if v2 == v1:
            continue
        sig = tuple((v2 & bMask).bit_count() for bMask, _ in blocks)
        if sig not in reps:
            mask = 0
            for (bMask, bList), k in zip(blocks, sig):
                for idx in bList[:k]:
                    mask |= 1 << idx
            reps[sig] = mask
    return sorted(reps.items())


def branchesForProfile(prof):
    tag = "".join(str(x) for x in prof)
    p4 = prof[:4]
    if p4 == (0, 0, 1, 2):
        return [("disjoint", (3, 28, 224), (0, 1, 2, 3))]
    if p4 == (0, 0, 1, 3) and tag != "001354351":
        return [
            ("ov0", (3, 28), (0, 1, 2)),
            ("ov1", (3, 14), (0, 1, 2)),
            ("ov2", (3, 7), (0, 1, 2)),
        ]
    if tag == "001354351":
        ov0Blocks = [(3, [0, 1]), (28, [2, 3, 4]), (224, [5, 6, 7])]
        ov1Blocks = [(1, [0]), (2, [1]), (12, [2, 3]), (240, [4, 5, 6, 7])]
        out = [("ov2", (3, 7), (0, 1, 2))]
        for sig, v2 in canonicalV2Reps(28, ov0Blocks):
            out.append((f"ov0_{''.join(map(str, sig))}", (3, 28, v2), (0, 1, 2)))
        for sig, v2 in canonicalV2Reps(14, ov1Blocks):
            out.append((f"ov1_{''.join(map(str, sig))}", (3, 14, v2), (0, 1, 2)))
        return out
    raise ValueError(f"Profile {tag} not in top 6")


def buildSymmetryCutCnf(prof, fixedMasks, forbidWeights, withPunc):
    b = solve8.CnfBuilder(256)
    for target in range(256):
        tw = target.bit_count()
        b.addClause([
            w + 1 for w in range(256)
            if (target & w) == target and w.bit_count() - tw <= 2
        ])
    b.addClause([256])
    fixedSet = set(fixedMasks)
    for w in range(256):
        if w in fixedSet:
            b.addClause([w + 1])
        elif w.bit_count() in forbidWeights:
            b.addClause([-(w + 1)])
    for weight in range(0, 8):
        if weight not in forbidWeights:
            b.addEquals([w + 1 for w in range(256) if w.bit_count() == weight], prof[weight])
    if withPunc:
        for bitPos in range(8):
            b.addAtLeast([w + 1 for w in range(256) if (w >> bitPos) & 1], 14)

    stab = computeStabilizer(fixedMasks)
    blocks = atomBlocks(fixedMasks)
    swapPairs = swappableBlockPairs(blocks, stab)
    for cls in w7SortClauses(blocks, swapPairs):
        b.addClause(cls)
    return b


def countLines(path):
    with open(path, "rb") as fh:
        return sum(1 for _ in fh)


def runOneBranch(name, builder, flags, timeoutSec):
    cnfPath = workDir / f"{name}.cnf"
    rawLrat = workDir / f"{name}.raw.lrat"
    trimLrat = workDir / f"{name}.trim.lrat"
    builder.writeDimacs(cnfPath)
    t0 = time.perf_counter()
    try:
        cRes = subprocess.run(
            [str(cadicalBin), "--lrat", "--no-binary", *flags, str(cnfPath), str(rawLrat)],
            capture_output=True, text=True, timeout=timeoutSec,
        )
    except subprocess.TimeoutExpired:
        rawLrat.unlink(missing_ok=True)
        cnfPath.unlink(missing_ok=True)
        return None
    dt = time.perf_counter() - t0
    if cRes.returncode != 20:
        rawLrat.unlink(missing_ok=True)
        cnfPath.unlink(missing_ok=True)
        return None
    try:
        trRes = subprocess.run(
            [str(lratBin), "trim", str(cnfPath), str(rawLrat), str(trimLrat)],
            capture_output=True, text=True, timeout=240,
        )
    except subprocess.TimeoutExpired:
        rawLrat.unlink(missing_ok=True)
        trimLrat.unlink(missing_ok=True)
        cnfPath.unlink(missing_ok=True)
        return None
    rawLrat.unlink(missing_ok=True)
    if trRes.returncode != 0 or "OK " not in trRes.stdout:
        trimLrat.unlink(missing_ok=True)
        cnfPath.unlink(missing_ok=True)
        return None
    hasRat = 1 if "HAS_RAT=1" in trRes.stdout else 0
    lines = countLines(trimLrat)
    nBytes = trimLrat.stat().st_size
    trimLrat.unlink(missing_ok=True)
    cnfPath.unlink(missing_ok=True)
    return {"lines": lines, "bytes": nBytes, "hasRat": hasRat, "sec": round(dt, 3)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selftest", action="store_true", help="Run exhaustive Stab(F) soundness tests only (no solver).")
    parser.add_argument("--run-sat", action="store_true", help="Run CaDiCaL + lratTool on the top 6 profiles.")
    args = parser.parse_args()

    _, tight = solve8.enumProfiles()
    targets = [p for p in tight if "".join(str(x) for x in p) in topSixTags]
    require(len(targets) == 6, f"Expected 6 top profiles, got {len(targets)}")

    allChecks = {}
    for p in targets:
        tag = "".join(str(x) for x in p)
        checks = []
        for bName, fixedMasks, _ in branchesForProfile(p):
            res = verifyBranchSoundness(f"{tag}:{bName}", fixedMasks, p[7])
            checks.append(res)
        allChecks[tag] = checks
        minStab = min(c["stabOrder"] for c in checks)
        maxCl = max(c["sortClauses"] for c in checks)
        print(f"SELFTEST PASS {tag} (a7={p[7]}) branches={len(checks):2d} minStab={minStab:3d} maxSortClauses={maxCl:2d}")

    if args.selftest or not args.run_sat:
        print("Phase 5 exhaustive Stab(F) soundness self-test complete (0 solver calls).")
        return

    workDir.mkdir(parents=True, exist_ok=True)
    lratBin.parent.mkdir(parents=True, exist_ok=True)
    cRes = subprocess.run(["g++", "-O3", "-std=c++17", "-o", str(lratBin), str(lratSrc)], capture_output=True, text=True)
    require(cRes.returncode == 0, cRes.stderr)

    results = {}
    lock = threading.Lock()

    def worker(p):
        tag = "".join(str(x) for x in p)
        best = None
        for withPunc in (True, False):
            for flags in (("--unsat",), ()):
                totLines = 0
                totBytes = 0
                totSec = 0.0
                maxRat = 0
                maxBr = 0
                ok = True
                for bName, fixedMasks, forbidW in branchesForProfile(p):
                    builder = buildSymmetryCutCnf(p, fixedMasks, forbidW, withPunc)
                    r = runOneBranch(f"{tag}_{bName}_{int(withPunc)}_{len(flags)}", builder, flags, 90)
                    if r is None:
                        ok = False
                        break
                    totLines += r["lines"]
                    totBytes += r["bytes"]
                    totSec += r["sec"]
                    maxRat = max(maxRat, r["hasRat"])
                    maxBr = max(maxBr, r["lines"])
                if ok and maxRat == 0:
                    if best is None or totLines < best["trimLines"]:
                        best = {
                            "tag": tag,
                            "a7": p[7],
                            "withPunc": withPunc,
                            "flags": list(flags),
                            "branches": len(branchesForProfile(p)),
                            "trimLines": totLines,
                            "trimBytes": totBytes,
                            "maxBranchLines": maxBr,
                            "hasRat": maxRat,
                            "sec": round(totSec, 3),
                        }
        with lock:
            if best:
                results[tag] = best
                print(
                    f"DONE {tag} punc={int(best['withPunc'])} flags={best['flags']} "
                    f"br={best['branches']:2d} trim={best['trimLines']:,} maxBr={best['maxBranchLines']:,} RAT={best['hasRat']} {best['sec']:.2f}s",
                    flush=True,
                )
            else:
                print(f"FAIL {tag}", flush=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        list(ex.map(worker, targets))

    outPath = Path("/tmp/exact8/phase5Results.json")
    outPath.write_text(json.dumps({"checks": allChecks, "results": results}, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
