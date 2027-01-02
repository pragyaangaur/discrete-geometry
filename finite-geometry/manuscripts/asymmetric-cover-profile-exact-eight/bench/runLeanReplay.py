import json
import os
import shutil
import subprocess
import time
from pathlib import Path

benchDir = Path(__file__).resolve().parent
leanBin = shutil.which("lean") or str(Path.home() / ".elan/bin/lean")
metaList = json.loads((benchDir / "emitMeta.json").read_text(encoding="utf-8"))

TIMEOUT_SEC = 180
MAX_RSS_MIB = 10240.0

if not Path(leanBin).is_file():
    raise RuntimeError(f"lean binary not found: {leanBin}")

ver = subprocess.run([leanBin, "--version"], capture_output=True, text=True)
print("LEAN:", ver.stdout.strip(), "bin:", leanBin, flush=True)

results = []
for rec in metaList:
    leanPath = benchDir / rec["leanFile"]
    safe = leanPath.stem
    t0 = time.perf_counter()
    proc = subprocess.Popen(
        [leanBin, str(leanPath)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    deadline = t0 + TIMEOUT_SEC
    peakVmRss = 0.0
    failReason = None
    while True:
        pid, status, ru = os.wait4(proc.pid, os.WNOHANG)
        if pid != 0:
            dt = time.perf_counter() - t0
            rc = os.waitstatus_to_exitcode(status)
            out = proc.stdout.read()
            err = proc.stderr.read()
            rssMib = max(peakVmRss, ru.ru_maxrss / 1024.0)
            expectedAx = f"'{safe}.unsat' does not depend on any axioms"
            ok = (rc == 0 and expectedAx in out and not err.strip())
            row = {
                **rec,
                "leanSec": round(dt, 2),
                "peakRssMib": round(rssMib, 1),
                "rc": rc,
                "status": "PASS" if ok else (failReason or f"FAIL_RC_{rc}"),
                "axioms": "none" if expectedAx in out else out.strip()[:200],
                "stderr": err.strip()[:300],
            }
            results.append(row)
            print(
                f"{row['status']:12s} {row['branch']:34s} lrat={row['lratLines']:6d} "
                f"lean={row['leanBytes']/1048576:6.2f} MiB time={dt:6.2f}s rss={rssMib:7.1f} MiB rc={rc}",
                flush=True,
            )
            if not ok and failReason:
                print(f"  FAILURE_REASON: {failReason}", flush=True)
            break
        try:
            for line in Path(f"/proc/{proc.pid}/status").read_text().splitlines():
                if line.startswith("VmRSS:"):
                    mb = int(line.split()[1]) / 1024.0
                    if mb > peakVmRss:
                        peakVmRss = mb
                    if mb > MAX_RSS_MIB:
                        failReason = f"MEM_CAP_EXCEEDED ({mb:.1f} MiB > {MAX_RSS_MIB:.0f} MiB)"
                        proc.kill()
                    break
        except OSError:
            pass
        if time.perf_counter() > deadline and failReason is None:
            failReason = f"TIMEOUT (>{TIMEOUT_SEC}s)"
            proc.kill()
        time.sleep(0.1)

    if results[-1]["status"] != "PASS":
        print("STOPPING STEP-UP AT FIRST FAILURE.", flush=True)
        break

(benchDir / "results.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
print("Wrote", benchDir / "results.json")
