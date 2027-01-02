import argparse
import hashlib
import json
import sys
from pathlib import Path

repoScripts = Path(__file__).resolve().parent
sys.path.insert(0, str(repoScripts))
import solve8

code8 = [
    31, 41, 46, 66, 79, 101, 111, 115, 124, 143, 147, 148,
    189, 190, 216, 221, 222, 227, 236, 240, 247, 251, 255,
]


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
    assert ok, f"code8 rejected: {msg}"

    # Verify M=22 drops cannot satisfy covering + profile
    okDrop, _ = checkAssignmentCoversAndProfile(code8[:-1], prof23)
    assert not okDrop, "code8[:-1] should fail!"

    # Verify canonical clause prefix: first 256 clauses cover targets 0..255 in order
    b = buildCanonicalCnf(prof23, forcedTrue=(), forbidWeights=(), withPunc=True)
    assert b.numVars >= 256
    assert len(b.clauses) >= 257
    for target in range(256):
        expected = tuple(
            w + 1 for w in range(256)
            if (target & w) == target and w.bit_count() - target.bit_count() <= 2
        )
        assert b.clauses[target] == expected, f"clause {target} mismatch"
    assert b.clauses[256] == (256,)
    print(f"generateCnf8 SELFTEST PASS: vars={b.numVars}, clauses={len(b.clauses)}, code8 verified, M=22 rejected.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--profile", type=str, help="9-digit or comma-separated profile")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    if args.selftest:
        runSelfTest()
        return

    if not args.profile or not args.out:
        parser.error("Provide --selftest or both --profile and --out")

    if "," in args.profile:
        prof = tuple(int(x) for x in args.profile.split(","))
    else:
        prof = tuple(int(ch) for ch in args.profile)
    assert len(prof) == 9
    b = buildCanonicalCnf(prof)
    b.writeDimacs(args.out)
    print(json.dumps({"vars": b.numVars, "clauses": len(b.clauses), "sha256": sha256File(args.out)}))


if __name__ == "__main__":
    main()
