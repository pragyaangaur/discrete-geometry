import argparse
import gzip
import hashlib
import json
import resource
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

scriptDir = Path(__file__).resolve().parent
defaultLratSrc = scriptDir / "lratTool.cpp"
_cadicalFound = shutil.which("cadical")
defaultCadical = Path(_cadicalFound) if _cadicalFound else None


def resolveInDir(baseDir, relName):
    baseResolved = baseDir.resolve()
    target = (baseResolved / relName).resolve()
    if not target.is_relative_to(baseResolved):
        raise ValueError(f"Path escapes base directory: {relName}")
    return target


def sha256File(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ensureLratBin(lratBin, lratSrc):
    if lratBin.is_file():
        return lratBin
    lratBin.parent.mkdir(parents=True, exist_ok=True)
    res = subprocess.run(
        ["g++", "-O3", "-std=c++17", "-o", str(lratBin), str(lratSrc)],
        capture_output=True, text=True,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Failed to compile lratTool.cpp:\n{res.stderr}")
    return lratBin


def checkOneLrat(lratBin, cnfPath, lratPath, requirePureRup=True):
    with tempfile.TemporaryDirectory() as td:
        if lratPath.suffix == ".gz":
            rawPath = Path(td) / lratPath.stem
            with gzip.open(lratPath, "rb") as src, open(rawPath, "wb") as dst:
                shutil.copyfileobj(src, dst)
            target = rawPath
        else:
            target = lratPath

        res = subprocess.run(
            [str(lratBin), "check", str(cnfPath), str(target)],
            capture_output=True, text=True,
        )
        if res.returncode != 0 or "OK " not in res.stdout:
            return False, f"FAIL rc={res.returncode} out={res.stdout.strip()} err={res.stderr.strip()}"
        if requirePureRup and "HAS_RAT=1" in res.stdout:
            return False, f"FAIL expected pure RUP (HAS_RAT=0), got: {res.stdout.strip()}"
        return True, res.stdout.strip()


def runSelfTest(lratBin):
    # Tiny UNSAT formula: (x1) AND (-x1)
    with tempfile.TemporaryDirectory() as td:
        tdPath = Path(td)
        cnfPath = tdPath / "tiny.cnf"
        cnfPath.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="ascii")
        # Valid pure-RUP LRAT: derive empty clause 3 using hints 1 2
        lratPath = tdPath / "tiny.lrat"
        lratPath.write_text("3 0 1 2 0\n", encoding="ascii")
        ok, msg = checkOneLrat(lratBin, cnfPath, lratPath, requirePureRup=True)
        assert ok, f"valid tiny LRAT failed: {msg}"

        # Gzipped replay test
        gzPath = tdPath / "tiny.lrat.gz"
        with open(lratPath, "rb") as src, gzip.open(gzPath, "wb") as dst:
            shutil.copyfileobj(src, dst)
        okGz, msgGz = checkOneLrat(lratBin, cnfPath, gzPath, requirePureRup=True)
        assert okGz, f"valid gzipped LRAT failed: {msgGz}"

        # Mutation test: corrupt hint must be rejected
        badPath = tdPath / "bad.lrat"
        badPath.write_text("3 0 99 0\n", encoding="ascii")
        okBad, _ = checkOneLrat(lratBin, cnfPath, badPath, requirePureRup=True)
        assert not okBad, "corrupt LRAT was erroneously accepted!"

    print("verify.py SELFTEST PASS: valid pure-RUP accepted, gzipped replay accepted, corrupt LRAT rejected.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("selftest", "replay", "regen"), required=True)
    parser.add_argument("--manifest", type=Path, help="verification.json path for replay/regen mode")
    parser.add_argument("--cert-dir", type=Path, help="Directory holding .lrat.gz certificates (and optional CNFs)")
    parser.add_argument("--cnf-dir", type=Path, help="Optional directory holding pre-generated CNF files for full LRAT replay")
    parser.add_argument("--lrat-bin", type=Path, default=None)
    parser.add_argument("--lrat-src", type=Path, default=defaultLratSrc)
    parser.add_argument("--cadical", type=Path, default=defaultCadical)
    parser.add_argument("--timeout", type=int, default=600, help="Subprocess timeout in seconds for regen mode")
    args = parser.parse_args()

    if args.mode == "selftest":
        if args.lrat_bin is not None:
            lratBin = ensureLratBin(args.lrat_bin, args.lrat_src)
            runSelfTest(lratBin)
        else:
            with tempfile.TemporaryDirectory() as td:
                lratBin = ensureLratBin(Path(td) / "lratTool", args.lrat_src)
                runSelfTest(lratBin)
        return

    if not args.manifest or not args.cert_dir:
        parser.error("Provide --manifest and --cert-dir for replay/regen mode.")

    data = json.loads(args.manifest.read_text(encoding="utf-8"))
    passed = 0

    if "profiles" in data:
        if args.mode == "regen":
            parser.error("regen mode requires a manifest with CNF filenames (data['branches']).")
        lratBin = ensureLratBin(args.lrat_bin, args.lrat_src) if args.cnf_dir else None
        items = [
            (profTag, br)
            for profTag, info in sorted(data["profiles"].items())
            for br in info["branches"]
        ]
        for idx, (profTag, entry) in enumerate(items, 1):
            label = f"{profTag}:{entry['branch']}"
            lratPath = resolveInDir(args.cert_dir, entry["file"])
            assert lratPath.is_file(), f"Missing certificate: {lratPath}"
            assert entry.get("hasRat") == 0, f"{label} manifest hasRat != 0"
            actualGzBytes = lratPath.stat().st_size
            assert actualGzBytes == entry["gzBytes"], f"{label} gzBytes mismatch: {actualGzBytes} != {entry['gzBytes']}"
            actualSha = sha256File(lratPath)
            assert actualSha == entry["sha256"], f"{label} sha256 mismatch"
            rawBytes = 0
            rawLines = 0
            with gzip.open(lratPath, "rb") as fh:
                for chunk in iter(lambda: fh.read(1 << 20), b""):
                    rawBytes += len(chunk)
                    rawLines += chunk.count(b"\n")
            assert rawBytes == entry["trimBytes"], f"{label} trimBytes mismatch: {rawBytes} != {entry['trimBytes']}"
            assert rawLines == entry["lines"], f"{label} lines mismatch: {rawLines} != {entry['lines']}"
            if args.cnf_dir:
                cnfName = entry.get("cnfFile")
                if cnfName:
                    cnfPath = resolveInDir(args.cnf_dir, cnfName)
                    ok, msg = checkOneLrat(lratBin, cnfPath, lratPath, requirePureRup=True)
                    assert ok, f"{label}: {msg}"
            passed += 1
            print(f"[{idx:02d}/{len(items)}] PASS {label} ({rawLines:,} lines, {actualGzBytes / 1048576:.2f} MB gz)")
        print(f"VERIFIED {passed}/{len(items)} pure-RUP certificate archives (SHA-256, sizes, line counts, HAS_RAT=0).")
        return

    lratBin = ensureLratBin(args.lrat_bin, args.lrat_src)
    branches = data["branches"]
    if args.mode == "regen" and (args.cadical is None or not Path(args.cadical).is_file()):
        parser.error("Provide --cadical pointing to a CaDiCaL binary for regen mode.")

    for idx, entry in enumerate(branches, 1):
        cnfPath = resolveInDir(args.cert_dir, entry["cnfFile"])
        lratPath = resolveInDir(args.cert_dir, entry["lratFile"])
        if args.mode == "replay":
            actualCnf = sha256File(cnfPath)
            assert actualCnf == entry["cnfSha256"], f"CNF SHA mismatch on {entry['branchId']}"
            actualLrat = sha256File(lratPath)
            assert actualLrat == entry["lratTrimSha256"], f"LRAT SHA mismatch on {entry['branchId']}"
            ok, msg = checkOneLrat(lratBin, cnfPath, lratPath, requirePureRup=True)
            assert ok, f"{entry['branchId']}: {msg}"
        else:
            with tempfile.TemporaryDirectory() as td:
                rawPath = Path(td) / "raw.lrat"
                trimPath = Path(td) / "trim.lrat"
                cRes = subprocess.run(
                    [str(args.cadical), "--lrat", "--no-binary", *entry.get("flags", []), str(cnfPath), str(rawPath)],
                    capture_output=True, text=True, timeout=args.timeout,
                )
                assert cRes.returncode == 20, f"{entry['branchId']} rc={cRes.returncode}"
                trRes = subprocess.run(
                    [str(lratBin), "trim", str(cnfPath), str(rawPath), str(trimPath)],
                    capture_output=True, text=True, timeout=args.timeout,
                )
                assert trRes.returncode == 0 and "OK " in trRes.stdout, trRes.stdout
                assert "HAS_RAT=0" in trRes.stdout, f"{entry['branchId']} used RAT!"
        passed += 1
        print(f"[{idx:02d}/{len(branches)}] PASS {entry['branchId']}")

    maxRssMb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    print(f"VERIFIED {passed}/{len(branches)} pure-RUP branches (peak child RSS ~{maxRssMb:.1f} MB).")


if __name__ == "__main__":
    main()
