"""Rebuild Paper 136's classes and re-evaluate its polynomial certificates."""

from math import prod
from pathlib import Path
import os
import runpy
import subprocess
import sys
import tempfile

from check_seven_defects import (
    base,
    read,
    E,
    B,
    C,
    w,
    ctx,
    mul,
    strip,
    blade,
    triples,
    exact,
)


def monomial(packed):
    assert 0 <= packed < 32**7
    exponents = tuple((packed >> (5 * i)) % 32 for i in range(7))
    assert sum(exponents) == 9
    return exponents


def check_word(word, line):
    x, n, *data = map(int, line.split())
    assert len(word) == 35 and set(word) <= set("012")
    assert -1 <= x <= 7 and n >= 0 and len(data) == 3 * n
    if x == -1:
        assert n == 0
        return x, n
    missing = sum(
        (prod(w[j] for j in t) for d, t in zip(word, triples) if d == "1"),
        ctx.constant(0),
    )
    H = missing * (6 * E**2 - 7 * B) - 6 * E * B + 6 * C
    if x != 7:
        form = {blade(t): int(d) - 1 for d, t in zip(word, triples) if d != "1"}
        link = strip(form, x)
        second = mul(link, link)
        third = mul(second, link)

        def norm(A, divisor):
            return sum(
                exact(v, divisor) ** 2 * prod(w[j] for j in range(7) if k >> j & 1)
                for k, v in A.items()
            )

        P = w[x] ** 2 * norm(second, 2)
        Q = w[x] ** 3 * norm(third, 6)
        H += 6 * E * P - 7 * Q
    remainder = 2 * H
    for a, b, k in zip(data[::3], data[1::3], data[2::3]):
        u, v = monomial(a), monomial(b)
        assert k > 0 and all((p + q) % 2 == 0 for p, q in zip(u, v))
        mid = tuple((p + q) // 2 for p, q in zip(u, v))
        remainder -= ctx.term(k, u) + ctx.term(k, v) - ctx.term(2 * k, mid)
    assert all(v >= 0 for v in remainder.coeffs())
    return x, n


def check_folder(folder, archive, orbits):
    words = (folder / "classes.txt").read_text().splitlines()
    lines = (folder / "squares.txt").read_text().splitlines()
    assert len(words) == len(set(words)) == len(lines) == 108759
    remaining = []
    count = 0
    for word, line in zip(words, lines):
        x, n = check_word(word, line)
        if x == -1:
            remaining.append(word)
        count += n
    assert count == 4568 and sorted(remaining) == archive["ternary"]
    cases = (folder / "bad.txt").read_text().splitlines()
    assert len(cases) == 25584 and list(orbits(cases)) == archive["doubled"]
    print(
        "Paper 136 passes. Recomputed 86,630 polynomial exclusions and both residual lists.",
        flush=True,
    )


def early():
    source = base / "seven-spatial-cuts"
    sys.path.insert(0, str(source))
    try:
        orbits = runpy.run_path(str(source / "verify.py"))["orbits"]
    finally:
        sys.path.pop(0)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)

        def call(*cmd):
            subprocess.run(cmd, check=True, cwd=folder)

        for name in ("types7", "tables"):
            call(sys.executable, "-B", source / (name + ".py"))
        for name in ("enum", "canon", "check"):
            call(
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                source / (name + ".cpp"),
                "-o",
                folder / name,
            )
            call(folder / name)
        archive = read("seven-spatial-cuts/remaining.json.gz")
        check_folder(folder, archive, orbits)
        # The second enumeration reads the parent lists, class representatives
        # and doubled face sets. It does not read the first sphere generator's
        # labelled cases or its intermediate sign-normalized words.
        with (folder / "double_faces.txt").open("w") as out:
            for tree, parents, faces in archive["doubled"]:
                print(
                    tree,
                    *parents,
                    len(faces),
                    *(i for face in faces for i in face),
                    file=out
                )
        call(
            os.environ.get("CXX", "c++"),
            "-O3",
            "-std=c++17",
            Path(__file__).resolve().with_name("seven_coverage.cpp"),
            "-o",
            folder / "coverage",
        )
        call(folder / "coverage")
    for name in (
        "strict-spatial-cuts",
        "signed-arc-mixtures",
        "quadratic-arc-products",
    ):
        subprocess.run([sys.executable, "-B", base / name / "verify.py"], check=True)


if __name__ == "__main__":
    early()
    from check_seven_doubled import audit

    audit()
