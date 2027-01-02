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
sys.path.insert(0, str(scriptDir))
import generateCnf8

defaultLratSrc = scriptDir / "lratTool.cpp"
_cadicalFound = shutil.which("cadical")
defaultCadical = Path(_cadicalFound) if _cadicalFound else None


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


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
        require(ok, f"valid tiny LRAT failed: {msg}")

        # Gzipped replay test
        gzPath = tdPath / "tiny.lrat.gz"
        with open(lratPath, "rb") as src, gzip.open(gzPath, "wb") as dst:
            shutil.copyfileobj(src, dst)
        okGz, msgGz = checkOneLrat(lratBin, cnfPath, gzPath, requirePureRup=True)
        require(okGz, f"valid gzipped LRAT failed: {msgGz}")

        # Mutation test: corrupt hint must be rejected
        badPath = tdPath / "bad.lrat"
        badPath.write_text("3 0 99 0\n", encoding="ascii")
        okBad, _ = checkOneLrat(lratBin, cnfPath, badPath, requirePureRup=True)
        require(not okBad, "corrupt LRAT was erroneously accepted!")

    print("verify.py SELFTEST PASS: valid pure-RUP accepted, gzipped replay accepted, corrupt LRAT rejected.")


def loadAndValidateManifestProfiles(data, specs):
    require("profiles" in data and isinstance(data["profiles"], dict), "Manifest missing 'profiles' dict")
    expectedMap = {(s["tag"], s["branch"]): s for s in specs}

    seenKeys = set()
    seenFiles = set()
    manifestMap = {}
    for profTag, info in data["profiles"].items():
        require(isinstance(info, dict) and "branches" in info, f"Profile {profTag} missing 'branches'")
        phase = info.get("phase")
        for br in info["branches"]:
            bname = br.get("branch")
            require(bname is not None, f"Profile {profTag} has branch entry missing 'branch'")
            key = (profTag, bname)
            require(key not in seenKeys, f"Duplicate manifest branch: {profTag}:{bname}")
            seenKeys.add(key)

            fname = br.get("file")
            require(fname is not None, f"{profTag}:{bname} missing 'file'")
            require(fname not in seenFiles, f"Duplicate manifest certificate file: {fname}")
            seenFiles.add(fname)

            manifestMap[key] = (phase, br)

    expectedKeys = set(expectedMap.keys())
    missing = sorted(expectedKeys - seenKeys)
    extra = sorted(seenKeys - expectedKeys)
    require(not missing, f"Missing {len(missing)} expected branches in manifest: {missing[:5]}")
    require(not extra, f"Unexpected {len(extra)} extra branches in manifest: {extra[:5]}")

    require(
        data.get("totalCertificates") == len(expectedKeys),
        f"Manifest totalCertificates {data.get('totalCertificates')} != expected {len(expectedKeys)}",
    )
    require(
        len(data["profiles"]) == len({s["tag"] for s in specs}),
        f"Manifest profile count {len(data['profiles'])} != expected {len({s['tag'] for s in specs})}",
    )

    ordered = []
    for s in specs:
        phase, br = manifestMap[(s["tag"], s["branch"])]
        require(phase == s["phase"], f"{s['tag']}:{s['branch']} phase mismatch: {phase} != {s['phase']}")
        require(br.get("file") == s["file"], f"{s['tag']}:{s['branch']} file mismatch: {br.get('file')} != {s['file']}")
        require(br.get("cnfFile") == s["cnfFile"], f"{s['tag']}:{s['branch']} cnfFile mismatch: {br.get('cnfFile')} != {s['cnfFile']}")
        require("cnfSha256" in br, f"{s['tag']}:{s['branch']} missing cnfSha256 in manifest")
        ordered.append((s, br))
    return ordered


def verifyProfilesMode(args, data):
    specs = generateCnf8.expectedBranches()
    pairs = loadAndValidateManifestProfiles(data, specs)

    if args.mode == "regen" and (args.cadical is None or not Path(args.cadical).is_file()):
        raise RuntimeError("Provide --cadical pointing to a CaDiCaL binary for regen mode.")

    with tempfile.TemporaryDirectory() as td:
        tdPath = Path(td)
        if args.lrat_bin is not None:
            lratBin = ensureLratBin(args.lrat_bin, args.lrat_src)
        else:
            lratBin = ensureLratBin(tdPath / "lratTool", args.lrat_src)

        cnfWorkDir = args.cnf_dir if args.cnf_dir else (tdPath / "cnfs")
        if not args.cnf_dir:
            cnfWorkDir.mkdir(parents=True, exist_ok=True)

        passed = 0
        for idx, (spec, entry) in enumerate(pairs, 1):
            label = f"{spec['tag']}:{spec['branch']}"
            lratPath = resolveInDir(args.cert_dir, spec["file"])
            require(lratPath.is_file(), f"Missing certificate: {lratPath}")
            require(entry.get("hasRat") == 0, f"{label} manifest hasRat != 0")

            actualGzBytes = lratPath.stat().st_size
            require(actualGzBytes == entry["gzBytes"], f"{label} gzBytes mismatch: {actualGzBytes} != {entry['gzBytes']}")
            actualSha = sha256File(lratPath)
            require(actualSha == entry["sha256"], f"{label} sha256 mismatch: {actualSha} != {entry['sha256']}")

            rawBytes = 0
            rawLines = 0
            with gzip.open(lratPath, "rb") as fh:
                for chunk in iter(lambda: fh.read(1 << 20), b""):
                    rawBytes += len(chunk)
                    rawLines += chunk.count(b"\n")
            require(rawBytes == entry["trimBytes"], f"{label} trimBytes mismatch: {rawBytes} != {entry['trimBytes']}")
            require(rawLines == entry["lines"], f"{label} lines mismatch: {rawLines} != {entry['lines']}")

            cnfPath = resolveInDir(cnfWorkDir, spec["cnfFile"])
            if not args.cnf_dir:
                builder = spec["build"]()
                builder.writeDimacs(cnfPath)
            else:
                require(cnfPath.is_file(), f"Missing CNF file: {cnfPath}")

            actualCnfSha = sha256File(cnfPath)
            require(
                actualCnfSha == entry["cnfSha256"],
                f"{label} cnfSha256 mismatch: {actualCnfSha} != {entry['cnfSha256']}",
            )

            if args.mode == "replay":
                ok, msg = checkOneLrat(lratBin, cnfPath, lratPath, requirePureRup=True)
                require(ok, f"{label}: {msg}")
            else:
                rawPath = tdPath / "raw.lrat"
                trimPath = tdPath / "trim.lrat"
                cRes = subprocess.run(
                    [str(args.cadical), "--lrat", "--no-binary", *spec["flags"], str(cnfPath), str(rawPath)],
                    capture_output=True, text=True, timeout=args.timeout,
                )
                require(cRes.returncode == 20, f"{label} cadical rc={cRes.returncode}")
                trRes = subprocess.run(
                    [str(lratBin), "trim", str(cnfPath), str(rawPath), str(trimPath)],
                    capture_output=True, text=True, timeout=args.timeout,
                )
                require(trRes.returncode == 0 and "OK " in trRes.stdout, f"{label} trim failed: {trRes.stdout}")
                require("HAS_RAT=0" in trRes.stdout, f"{label} used RAT!")
                rawPath.unlink(missing_ok=True)
                trimPath.unlink(missing_ok=True)

            if not args.cnf_dir:
                cnfPath.unlink(missing_ok=True)

            passed += 1
            print(f"[{idx:02d}/{len(pairs)}] PASS {label} ({rawLines:,} lines, {actualGzBytes / 1048576:.2f} MB gz)")

        maxRssMb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
        modeLabel = "replayed against regenerated CNFs" if not args.cnf_dir else "replayed against --cnf-dir CNFs"
        if args.mode == "regen":
            modeLabel = "regenerated with CaDiCaL and trimmed pure-RUP"
        print(f"VERIFIED {passed}/{len(pairs)} pure-RUP branches ({modeLabel}, HAS_RAT=0, peak child RSS ~{maxRssMb:.1f} MB).")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("selftest", "replay", "regen"), required=True)
    parser.add_argument("--manifest", type=Path, help="verification.json path for replay/regen mode")
    parser.add_argument("--cert-dir", type=Path, help="Directory holding .lrat.gz certificates")
    parser.add_argument("--cnf-dir", type=Path, help="Optional pre-generated CNF directory (otherwise regenerated deterministically)")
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
    if "profiles" in data:
        verifyProfilesMode(args, data)
        return

    require("branches" in data, "Manifest missing both 'profiles' and 'branches'")
    with tempfile.TemporaryDirectory() as td:
        lratBin = ensureLratBin(args.lrat_bin, args.lrat_src) if args.lrat_bin else ensureLratBin(Path(td) / "lratTool", args.lrat_src)
        branches = data["branches"]
        if args.mode == "regen" and (args.cadical is None or not Path(args.cadical).is_file()):
            parser.error("Provide --cadical pointing to a CaDiCaL binary for regen mode.")

        passed = 0
        for idx, entry in enumerate(branches, 1):
            cnfPath = resolveInDir(args.cert_dir, entry["cnfFile"])
            lratPath = resolveInDir(args.cert_dir, entry["lratFile"])
            if args.mode == "replay":
                actualCnf = sha256File(cnfPath)
                require(actualCnf == entry["cnfSha256"], f"CNF SHA mismatch on {entry['branchId']}")
                actualLrat = sha256File(lratPath)
                require(actualLrat == entry["lratTrimSha256"], f"LRAT SHA mismatch on {entry['branchId']}")
                ok, msg = checkOneLrat(lratBin, cnfPath, lratPath, requirePureRup=True)
                require(ok, f"{entry['branchId']}: {msg}")
            else:
                rawPath = Path(td) / "raw.lrat"
                trimPath = Path(td) / "trim.lrat"
                cRes = subprocess.run(
                    [str(args.cadical), "--lrat", "--no-binary", *entry.get("flags", []), str(cnfPath), str(rawPath)],
                    capture_output=True, text=True, timeout=args.timeout,
                )
                require(cRes.returncode == 20, f"{entry['branchId']} rc={cRes.returncode}")
                trRes = subprocess.run(
                    [str(lratBin), "trim", str(cnfPath), str(rawPath), str(trimPath)],
                    capture_output=True, text=True, timeout=args.timeout,
                )
                require(trRes.returncode == 0 and "OK " in trRes.stdout, trRes.stdout)
                require("HAS_RAT=0" in trRes.stdout, f"{entry['branchId']} used RAT!")
            passed += 1
            print(f"[{idx:02d}/{len(branches)}] PASS {entry['branchId']}")

    maxRssMb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    print(f"VERIFIED {passed}/{len(branches)} pure-RUP branches (peak child RSS ~{maxRssMb:.1f} MB).")


if __name__ == "__main__":
    main()
