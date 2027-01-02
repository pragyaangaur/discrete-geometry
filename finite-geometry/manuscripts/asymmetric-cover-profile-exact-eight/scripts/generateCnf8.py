import argparse
import hashlib
import json
import sys
from pathlib import Path

repoScripts = Path(__file__).resolve().parent
sys.path.insert(0, str(repoScripts))
import phase5SymmetryCut as p5
import solve8

code8 = [
    31, 41, 46, 66, 79, 101, 111, 115, 124, 143, 147, 148,
    189, 190, 216, 221, 222, 227, 236, 240, 247, 251, 255,
]

analyticElims = {
    "001263631": "triSlack0_mod3_a3=2",
    "001263541": "triSlack0_mod3_a3=2",
    "001263451": "triSlack0_mod3_a3=2",
    "001434541": "triSlack0_convexity_a5=4",
    "010434451": "triSlack0_convexity_a5=4",
    "001434451": "triSlack0_convexity_a5=4",
}

p4WinningVariant = {
    "0012441001": "0012-punc-uns",
    "001244461": "0012-nopu-uns",
    "001244551": "0012-nopu-def",
    "001244641": "0012-nopu-uns",
    "001244731": "0012-punc-uns",
    "001244821": "0012-punc-uns",
    "001244911": "0012-punc-uns",
    "001245361": "0012-nopu-def",
    "001245451": "0012-punc-uns",
    "001245541": "0012-nopu-def",
    "001245631": "0012-nopu-uns",
    "001245721": "0012-punc-uns",
    "001245811": "0012-nopu-uns",
    "001246351": "0012-nopu-def",
    "001246441": "0012-punc-uns",
    "001246531": "0012-nopu-def",
    "001246621": "0012-punc-uns",
    "001247341": "0012-punc-uns",
    "001247431": "0012-nopu-uns",
    "001248241": "0012-punc-uns",
    "001254361": "0012-nopu-uns",
    "001254451": "0012-nopu-def",
    "001254541": "0012-nopu-def",
    "001254631": "0012-punc-uns",
    "001254721": "0012-nopu-def",
    "001255351": "0012-nopu-def",
    "001255441": "0012-punc-uns",
    "001255531": "0012-punc-uns",
    "001344451": "0013-ov-punc-uns",
    "001344541": "0013-ov-punc-uns",
    "001344631": "0013-ov-punc-uns",
    "001435351": "0013-ov-punc-uns",
    "002244451": "0022-nopu-uns",
    "002244541": "0022-nopu-uns",
    "002245351": "0022-punc-uns",
    "003144451": "0031-v1-punc-uns",
    "010344451": "0103-uv1-punc-uns",
    "010344541": "0103-uv1-punc-uns",
    "010345351": "0103-uv1-punc-uns",
    "011244451": "0112-u1u2-nopu-uns",
    "100344451": "1003-v1-nopu-uns",
}

p5Winners = {
    "001256341": (False, ["--unsat"]),
    "001264351": (True, ["--unsat"]),
    "001264441": (True, ["--unsat"]),
    "001345351": (True, []),
    "001345441": (True, ["--unsat"]),
    "001354351": (True, ["--unsat"]),
}


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def buildCanonicalCnf(prof, forcedTrue=(), forbidWeights=(), withPunc=True, extraClauses=()):
    b = solve8.CnfBuilder(256)
    # Clauses 1..256: downward radius-2 covering of every subset target in 0..255.
    for target in range(256):
        tw = target.bit_count()
        b.addClause([
            w + 1 for w in range(256)
            if (target & w) == target and w.bit_count() - tw <= 2
        ])
    # Force all-ones word (bitmask 255 => var 256).
    b.addClause([256])

    forcedSet = set(forcedTrue)
    for w in range(256):
        if w in forcedSet:
            b.addClause([w + 1])
        elif w.bit_count() in forbidWeights:
            b.addClause([-(w + 1)])

    for weight in range(0, 8):
        if weight not in forbidWeights:
            b.addEquals([w + 1 for w in range(256) if w.bit_count() == weight], prof[weight])

    if withPunc:
        for bitPos in range(8):
            b.addAtLeast([w + 1 for w in range(256) if (w >> bitPos) & 1], 14)

    for cls in extraClauses:
        b.addClause(cls)
    return b


def p4VariantsFor(prof, tag):
    p4 = prof[:4]
    if p4 == (0, 0, 1, 2):
        return [
            ("0012-nopu-uns", [lambda p=prof: buildCanonicalCnf(p, (3, 28, 224), (0, 1, 2, 3), False)], ["--unsat"]),
            ("0012-nopu-def", [lambda p=prof: buildCanonicalCnf(p, (3, 28, 224), (0, 1, 2, 3), False)], []),
            ("0012-punc-uns", [lambda p=prof: buildCanonicalCnf(p, (3, 28, 224), (0, 1, 2, 3), True)], ["--unsat"]),
        ]
    if p4 == (0, 1, 0, 3):
        return [
            ("0103-uv1-nopu-uns", [
                lambda p=prof: buildCanonicalCnf(p, (1, 14), (0, 1, 2), False),
                lambda p=prof: buildCanonicalCnf(p, (1, 7), (0, 1, 2), False),
            ], ["--unsat"]),
            ("0103-uv1-punc-uns", [
                lambda p=prof: buildCanonicalCnf(p, (1, 14), (0, 1, 2), True),
                lambda p=prof: buildCanonicalCnf(p, (1, 7), (0, 1, 2), True),
            ], ["--unsat"]),
        ]
    if p4 == (0, 1, 1, 2):
        return [
            ("0112-u1u2-nopu-uns", [
                lambda p=prof: buildCanonicalCnf(p, (1, 6), (0, 1, 2), False),
                lambda p=prof: buildCanonicalCnf(p, (1, 3), (0, 1, 2), False),
            ], ["--unsat"]),
            ("0112-u1u2-punc-uns", [
                lambda p=prof: buildCanonicalCnf(p, (1, 6), (0, 1, 2), True),
                lambda p=prof: buildCanonicalCnf(p, (1, 3), (0, 1, 2), True),
            ], ["--unsat"]),
        ]
    if p4 == (0, 0, 3, 1):
        return [
            ("0031-v1-nopu-uns", [lambda p=prof: buildCanonicalCnf(p, (7,), (0, 1, 3), False)], ["--unsat"]),
            ("0031-v1-punc-uns", [lambda p=prof: buildCanonicalCnf(p, (7,), (0, 1, 3), True)], ["--unsat"]),
        ]
    if p4 == (1, 0, 0, 3):
        return [
            ("1003-v1-nopu-uns", [lambda p=prof: buildCanonicalCnf(p, (0, 7), (0, 1, 2), False)], ["--unsat"]),
            ("1003-v1-punc-uns", [lambda p=prof: buildCanonicalCnf(p, (0, 7), (0, 1, 2), True)], ["--unsat"]),
        ]
    if p4 == (0, 0, 2, 2):
        return [
            ("0022-nopu-uns", [
                lambda p=prof: buildCanonicalCnf(p, (3, 12), (0, 1), False),
                lambda p=prof: buildCanonicalCnf(p, (3, 6), (0, 1), False),
            ], ["--unsat"]),
            ("0022-punc-uns", [
                lambda p=prof: buildCanonicalCnf(p, (3, 12), (0, 1), True),
                lambda p=prof: buildCanonicalCnf(p, (3, 6), (0, 1), True),
            ], ["--unsat"]),
        ]
    if p4 in ((0, 0, 1, 3), (0, 0, 1, 4)):
        return [
            ("0013-ov-nopu-uns", [
                lambda p=prof: buildCanonicalCnf(p, (3, 28), (0, 1, 2), False),
                lambda p=prof: buildCanonicalCnf(p, (3, 14), (0, 1, 2), False),
                lambda p=prof: buildCanonicalCnf(p, (3, 7), (0, 1, 2), False),
            ], ["--unsat"]),
            ("0013-ov-punc-uns", [
                lambda p=prof: buildCanonicalCnf(p, (3, 28), (0, 1, 2), True),
                lambda p=prof: buildCanonicalCnf(p, (3, 14), (0, 1, 2), True),
                lambda p=prof: buildCanonicalCnf(p, (3, 7), (0, 1, 2), True),
            ], ["--unsat"]),
        ]
    raise ValueError(f"Unhandled Phase 4 profile {tag}")


def expectedBranches():
    _, tight = solve8.enumProfiles()
    require(len(tight) == 53, f"Expected 53 surviving profiles, got {len(tight)}")
    satProfiles = [p for p in tight if "".join(str(x) for x in p) not in analyticElims]
    require(len(satProfiles) == 47, f"Expected 47 SAT profiles, got {len(satProfiles)}")

    specs = []
    for prof in satProfiles:
        tag = "".join(str(x) for x in prof)
        if tag in p5Winners:
            withPunc, flags = p5Winners[tag]
            for bName, fixedMasks, forbidW in p5.branchesForProfile(prof):
                stem = f"p5_{tag}_{bName}"
                specs.append({
                    "tag": tag,
                    "phase": "phase5",
                    "branch": bName,
                    "file": f"{stem}.trim.lrat.gz",
                    "cnfFile": f"{stem}.cnf",
                    "flags": list(flags),
                    "withPunc": withPunc,
                    "build": lambda p=prof, fm=fixedMasks, fw=forbidW, wp=withPunc: p5.buildSymmetryCutCnf(p, fm, fw, wp),
                })
        elif tag in p4WinningVariant:
            vname = p4WinningVariant[tag]
            vmap = {vn: (fns, fl) for vn, fns, fl in p4VariantsFor(prof, tag)}
            require(vname in vmap, f"Unknown Phase 4 variant {vname} for {tag}")
            fns, flags = vmap[vname]
            for bi, fn in enumerate(fns):
                bName = f"{vname}_b{bi:02d}"
                stem = f"p4_{tag}_{bName}"
                specs.append({
                    "tag": tag,
                    "phase": "phase4",
                    "branch": bName,
                    "file": f"{stem}.trim.lrat.gz",
                    "cnfFile": f"{stem}.cnf",
                    "flags": list(flags),
                    "withPunc": None,
                    "build": fn,
                })
        else:
            raise RuntimeError(f"SAT profile {tag} missing from both p4WinningVariant and p5Winners")

    keys = [(s["tag"], s["branch"]) for s in specs]
    require(len(keys) == len(set(keys)), "Duplicate expected branch generated in code")
    require(len(specs) == 84, f"Expected 84 branches derived in code, got {len(specs)}")
    return specs


def checkAssignmentCoversAndProfile(words, prof):
    wSet = set(words)
    # 1. Exact radius-2 cover check
    for target in range(256):
        tw = target.bit_count()
        if not any((target & c) == target and c.bit_count() - tw <= 2 for c in wSet):
            return False, f"uncovered target {target}"
    # 2. Exact profile check
    actual = [0] * 9
    for c in wSet:
        actual[c.bit_count()] += 1
    if tuple(actual) != tuple(prof):
        return False, f"profile mismatch: {tuple(actual)} != {tuple(prof)}"
    # 3. Exact puncture lower bound per coordinate
    for bitPos in range(8):
        cnt = sum(1 for c in wSet if (c >> bitPos) & 1)
        if cnt < 14:
            return False, f"puncture bit {bitPos} has {cnt} < 14"
    return True, "ok"


def sha256File(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def runSelfTest():
    prof23 = (0, 0, 1, 2, 5, 7, 5, 2, 1)
    ok, msg = checkAssignmentCoversAndProfile(code8, prof23)
    require(ok, f"code8 rejected: {msg}")

    # Verify M=22 drops cannot satisfy covering + profile
    okDrop, _ = checkAssignmentCoversAndProfile(code8[:-1], prof23)
    require(not okDrop, "code8[:-1] should fail!")

    # Verify canonical clause prefix: first 256 clauses cover targets 0..255 in order
    b = buildCanonicalCnf(prof23, forcedTrue=(), forbidWeights=(), withPunc=True)
    require(b.numVars >= 256, f"numVars {b.numVars} < 256")
    require(len(b.clauses) >= 257, f"clause count {len(b.clauses)} < 257")
    for target in range(256):
        expected = tuple(
            w + 1 for w in range(256)
            if (target & w) == target and w.bit_count() - target.bit_count() <= 2
        )
        require(b.clauses[target] == expected, f"clause {target} mismatch")
    require(b.clauses[256] == (256,), "clause 256 must force all-ones word")

    specs = expectedBranches()
    require(len(specs) == 84, f"expected 84 branches, got {len(specs)}")
    print(f"generateCnf8 SELFTEST PASS: vars={b.numVars}, clauses={len(b.clauses)}, code8 verified, M=22 rejected, expectedBranches=84.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--profile", type=str, help="9-digit or comma-separated profile")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--out-dir", type=Path, help="Regenerate all 84 branch CNFs deterministically into this directory")
    args = parser.parse_args()

    if args.selftest:
        runSelfTest()
        return

    if args.out_dir:
        args.out_dir.mkdir(parents=True, exist_ok=True)
        specs = expectedBranches()
        summary = []
        for s in specs:
            b = s["build"]()
            cnfPath = args.out_dir / s["cnfFile"]
            b.writeDimacs(cnfPath)
            summary.append({
                "tag": s["tag"],
                "branch": s["branch"],
                "cnfFile": s["cnfFile"],
                "vars": b.numVars,
                "clauses": len(b.clauses),
                "cnfSha256": sha256File(cnfPath),
            })
        print(json.dumps({"count": len(summary), "branches": summary}, indent=2))
        return

    if not args.profile or not args.out:
        parser.error("Provide --selftest, --out-dir, or both --profile and --out")

    if "," in args.profile:
        prof = tuple(int(x) for x in args.profile.split(","))
    else:
        prof = tuple(int(ch) for ch in args.profile)
    require(len(prof) == 9, f"Expected profile of length 9, got {len(prof)}")
    b = buildCanonicalCnf(prof)
    b.writeDimacs(args.out)
    print(json.dumps({"vars": b.numVars, "clauses": len(b.clauses), "sha256": sha256File(args.out)}))


if __name__ == "__main__":
    main()
