"""Verify the finite bridge and the small polyhex spectra."""

from pathlib import Path
from math import isqrt
from subprocess import check_output, run
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions")


def h(n):
    return isqrt(12 * n - 4) + 1


def top(n):
    return n * n + (14 * n + 2) // 3


def forbid(d):
    while d and d % 9 == 0:
        d //= 9
    return d % 3 == 2


def missing(n):
    H = h(n)
    E = 6 * n + H - 3
    m = {E} if forbid(H * H - 12 * n + 3) else set()
    if n in (4, 5) or H * H < 12 * (n + 1) - 3 and forbid((H + 1) ** 2 - 12 * n + 3):
        m.add(E + 1)
    if n % 3 == 2:
        m.add(top(n) - 1)
    if n == 4:
        m.add(31)
    if n == 5:
        m.add(40)
    if n == 9:
        m.add(64)
    return m


def want(n):
    upper = top(n) + 1 if n < 34 else min(4000, 38 * n - 296)
    return set(range(6 * n + h(n) - 3, upper)) - missing(n)


def axial():
    for s in range(1, 101):
        for x in range(s // 2 + 1):
            for y in range(x, s // 2 + 1):
                for z in range(y, s - y + 1):
                    L = 3 * s - x - y - z
                    if L > 100:
                        continue
                    N = ((s + 1) * (s + 2) - sum(i * (i + 1) for i in (x, y, z))) // 2
                    sides = (x, s - x - y, y, s - y - z, z, s - z - x)
                    pairs = list(zip(sides, sides[1:] + sides[:1]))
                    cuts = sum(a >= 2 and b >= 2 for a, b in pairs)
                    if any(a * b for a, b in pairs):
                        cuts = max(1, cuts)
                    for j in range(cuts + 1):
                        yield 6 * N + L - 5 * j, L, N - j


def area(S):
    # Use the actual hexagon corners in coordinates multiplied by three.
    offsets = [(1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)]
    p = sorted({(3 * x + i, 3 * y + j) for x, y in S for i, j in offsets})

    def chain(seq):
        q = []
        for x, y in seq:
            while len(q) >= 2:
                a, b = q[-2]
                c, d = q[-1]
                if (c - a) * (y - b) > (d - b) * (x - a):
                    break
                q.pop()
            q.append((x, y))
        return q[:-1]

    q = chain(p) + chain(reversed(p))
    A = sum(x * v - y * u for (x, y), (u, v) in zip(q, q[1:] + q[:1]))
    assert A % 3 == 0
    return A // 3


def verify():
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "hexes"
        run(
            ["cc", "-O2", here.parents[1] / "results/code/hexes.c", "-o", exe],
            check=True,
        )
        lines = check_output([exe, "9"], text=True).splitlines()
        assert len(lines) == 9
        for n, line in enumerate(lines, 1):
            assert line.startswith(f"n={n} ")
            assert set(map(int, line.split("values:")[1].split())) == want(n), n
    V = [set() if n < 10 else want(n) for n in range(667)]
    print("Targets", sum(map(len, V)))
    for A, L, N in axial():
        if A >= 4000:
            continue
        for n in range(max(L, 10), min(N, 666) + 1):
            V[n].discard(A)
    print("Remaining", sum(map(len, V)))
    for line in (here / "witnesses.txt").read_text().splitlines():
        n, A, *coords = map(int, line.split())
        S = set(zip(coords[::2], coords[1::2]))
        assert len(S) == n and len(coords) == 2 * n and area(S) == A
        todo = [next(iter(S))]
        seen = set(todo)
        while todo:
            x, y = todo.pop()
            for i, j in [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]:
                p = (x + i, y + j)
                if p in S and p not in seen:
                    todo.append(p)
                    seen.add(p)
        assert seen == S
        V[n].discard(A)
    leftovers = [(n, len(t), min(t)) for n, t in enumerate(V) if t]
    assert not leftovers, leftovers[:20]
    print("Verified the small spectra and all bridge targets.")


if __name__ == "__main__":
    verify()
