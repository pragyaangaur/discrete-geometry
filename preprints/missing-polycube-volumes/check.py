"""Verify enumeration output from a fresh build in a temporary directory."""

from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
rows = (here / "expected.txt").read_text().splitlines()
targets = [(n, 14) for n in (18, 25, 30, 34, 54, 70, 73, 82, 90, 118, 138, 142)]
targets += [(119, 16), (82, 17), (118, 17), (69, 19)]
with TemporaryDirectory() as tmp:
    exe = Path(tmp) / "verify"
    run(["c++", "-O3", "-std=c++17", here / "verify.cpp", "-o", exe], check=True)
    for n, m in targets:
        output = check_output([exe, str(n), str(m)], text=True).splitlines()
        if len(output) != m // 6 + 1 or output != rows[: len(output)]:
            raise ValueError((n, m, output))
        for k, line in enumerate(output):
            N, M, nodes, volumes, hits = map(int, line.split())
            if (N, M, hits) != (n + k, m - 6 * k, 0):
                raise ValueError(line)
        rows = rows[len(output) :]
        print(n, m, "checked", flush=True)
    if rows:
        raise ValueError(rows)
    for n, m in [(17, 14), (70, 17)]:
        control = run([exe, str(n), str(m)], capture_output=True, text=True)
        if control.returncode != 1 or not any(
            int(row.split()[-1]) > 0 for row in control.stdout.splitlines()
        ):
            raise ValueError(("positive control failed", n, m))
        print(n, m, "positive control passed", flush=True)
