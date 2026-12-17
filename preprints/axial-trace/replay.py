"""Rebuild the two certificates with square-root variables and binomial sums."""

import json
from math import comb, prod
from itertools import combinations
import axis
import crosscheck as c


def convert(p):
    out = {}
    for k, v in p.terms():
        assert all(t % 2 == 0 for t in k) and v == int(v)
        out[tuple(int(t) // 2 for t in k)] = int(v)
    return axis.ctx.from_dict(out)


def check(word, h):
    d = dict(zip(axis.triples, [int(x) - 1 for x in word]))
    form = {t: v * prod(c.w[i] for i in t) for t, v in d.items() if v}
    links = [
        {
            tuple(k for k in t if k != i): v * (-1) ** t.index(i)
            for t, v in form.items()
            if i in t
        }
        for i in axis.I
    ]
    trace = {}
    full = 0
    for i, a in enumerate(links):
        for j, b in enumerate(links):
            entry = c.mul(c.mul(a, b, True), form, True)
            full += c.inner(entry, entry)
            if i == j:
                for k, v in entry.items():
                    trace[k] = trace.get(k, 0) + v
                if i == h:
                    diag = c.inner(entry, entry)
    small, large = axis.certificate(word, h)
    p = c.polynomial(d, 2)
    weights = axis.w
    r = 8 * (sum(weights) - weights[h])

    def group(f):
        rows = [{} for _ in range(5)]
        for k, v in convert(f).terms():
            rows[int(k[h])][k[:h] + (0,) + k[h + 1 :]] = v
        return list(map(axis.ctx.from_dict, rows))

    expected = sum(
        row * r**i * sum(comb(4 - i, j) * weights[h] ** (i + j) for j in range(5 - i))
        for i, row in enumerate(group(p))
    )
    assert expected == small
    # The trace correction is evaluated before mapping back to ordinary weights.
    quotient = diag // c.w[h] ** 2
    assert quotient * c.w[h] ** 2 == diag
    q = p + c.E * (
        72 * diag
        - 62 * full
        + 18 * c.inner(trace, trace)
        - 144 * quotient * sum(t**2 for i, t in enumerate(c.w) if i != h)
    )
    assert large == sum(
        row * sum(comb(i, j) * r ** (i - j) * weights[h] ** j for j in range(i + 1))
        for i, row in enumerate(group(q))
    )
    assert axis.raw(word, h) == (convert(p), convert(q))
    print("Agreed", word)
    return form, links, p, full, c.inner(trace, trace)


if __name__ == "__main__":
    for x, h in json.loads((axis.here / "axes.json").read_text()).items():
        check(x, h)


def recount():
    import gzip

    with gzip.open(axis.base / "disks.json.gz") as stream:
        data = json.load(stream)
    conditional = set((axis.here / "remaining.txt").read_text().split())
    for _ in range(22):
        conditional.update(
            x
            for x, row in data.items()
            if row[0] == "avg" and any(t[0] in conditional for _, t in row[1])
        )
    disks = [c.disk(faces) for faces in c.ears(tuple(range(9)))]
    total = missing = 0
    seen = set()
    for (l, a), (r, b) in combinations(disks, 2):
        if len(l & r) != 9:
            continue
        total += 1
        x = min(
            "".join(str(1 + s * (a[t] - b[t])) for t in order)
            for s in (-1, 1)
            for order in (
                axis.triples,
                [tuple(sorted(7 - i for i in p)) for p in axis.triples],
            )
        )
        seen.add(x)
        missing += x in conditional
    assert seen == data.keys()
    assert (total, missing, len(conditional)) == (23391, 90, 45)
    print("Ear insertion agrees on the disk counts.")


if __name__ == "__main__":
    recount()


def chart_check(word, h):
    check(word, h)
    p, q = axis.raw(word, h)
    M, R = axis.link(word, 3)
    w = axis.w
    b = sum(w[i] for i in R)
    polys = iter(axis.paired(word, h))
    for j in [None] + M:
        v = list(w)
        t = 3 + w[j] if j is not None else None
        for i in M:
            if i == j:
                v[i] = 8 * b
            else:
                v[i] += b if t is None else b * (3 * t * t - 8)
        for i in R:
            v[i] *= 3 if t is None else 8 * t
        if j == h:
            assert p.compose(*v) == next(polys)
            continue
        u = sum(v) - v[h]
        low = v[h] - w[h]
        v[h] = 0 * w[h]
        parts = [{} for _ in range(5)]
        for k, a in p.terms():
            parts[int(k[h])][k[:h] + (0,) + k[h + 1 :]] = a
        num = low + (low + 5 * u) * w[h]
        assert sum(
            axis.ctx.from_dict(part).compose(*v) * num**i * (1 + w[h]) ** (4 - i)
            for i, part in enumerate(parts)
        ) == next(polys)
        v[h] = low + 5 * u + w[h]
        if R == [3, 4, 5]:
            assert q.compose(*v) == next(polys)
        elif j is not None:
            assert (q * (sum(w) - w[h])).compose(*v) == next(polys)
        else:
            x, y = (4, 6) if h == 0 else (2, 0)
            for a, d in [(x, y), (y, x)]:
                vals = list(w)
                vals[a] += w[d]
                assert q.compose(*(z.compose(*vals) for z in v)) == next(polys)
    assert next(polys, None) is None
    print("Chart expansions agree", word)


if __name__ == "__main__":
    for word, h in json.loads((axis.here / "paired.json").read_text()).items():
        chart_check(word, h)


def capped(f, i, u):
    out = [{} for _ in range(5)]
    for k, a in f.terms():
        out[int(k[i])][k[:i] + (0,) + k[i + 1 :]] = a
    return sum(
        axis.ctx.from_dict(row)
        * u**j
        * sum(comb(4 - j, l) * axis.w[i] ** (l + j) for l in range(5 - j))
        for j, row in enumerate(out)
    )


def two(word, indices):
    h, g, *order = indices
    F, L, P, N, T = check(word, h)
    w = axis.w
    b = sum(w[i] for i in axis.I if i not in (h, g))
    results = iter(axis.double(word, indices))
    assert next(results) == capped(capped(convert(P), g, 2 * b), h, 2 * b)
    if h != 2:
        outside = set(axis.I) - {h, g}
        edges = []
        for k in combinations(sorted(outside), 2):
            # Links here include the root of the contracted weight.
            u = c.w[g] * L[h].get(k, 0) - c.w[h] * L[g].get(k, 0)
            if u:
                assert u**2 == prod(c.w[i] ** 2 for i in (*k, h, g))
                edges.append(k)
        assert any(all(i in edge for edge in edges) for i in outside)
        factor = 35 if edges else 32
        a = {
            k: sum(c.w[i] * L[i].get(k, 0) for i in (h, g))
            for k in L[h].keys() | L[g].keys()
        }
        H = c.mul(c.mul(a, a, True), F, True)
        p = c.w[h] ** 2 + c.w[g] ** 2
        B = sum(c.w[i] ** 2 for i in axis.I if i not in (h, g))
        q = P * p**3 + c.E * (
            (18 * T - 50 * N) * p**3 + c.inner(H, H) * (60 * p - factor * B)
        )
        assert convert(q) == axis.raw(word, h, g)[1] * (w[h] + w[g]) ** 3
    else:
        check(word, g)
    for i, j in [(h, g), (g, h)]:
        if h == 2:
            z = capped(axis.raw(word, i)[1], j, w[i])
        else:
            z = axis.raw(word, h, g)[1]
        t = list(w)
        t[i] += 2 * b
        y = z.compose(*t)
        if order:
            for k, l in (order, order[::-1]):
                vals = list(w)
                vals[k] += w[l]
                assert next(results) == y.compose(*vals)
        else:
            assert next(results) == y
    assert next(results, None) is None
    print("Two-coordinate check passed", word, flush=True)


if __name__ == "__main__":
    for word, indices in json.loads((axis.here / "double.json").read_text()).items():
        two(word, indices)


def residual_check(word, row):
    i, j, m, n = row
    F, L, P, N, T = check(word, i)
    x = c.w
    p = x[i] ** 2 + x[j] ** 2
    a = {
        k: x[i] * L[i].get(k, 0) + x[j] * L[j].get(k, 0)
        for k in L[i].keys() | L[j].keys()
    }
    H = c.mul(c.mul(a, a, True), F, True)
    # Contract with the perpendicular axis and retain only outside blades.
    d = {
        k: x[j] * L[i].get(k, 0) - x[i] * L[j].get(k, 0)
        for k in L[i].keys() | L[j].keys()
        if not {i, j}.intersection(k)
    }
    f = {k: v for k, v in F.items() if i not in k and j not in k}
    loss = p * c.inner(f, f) + c.inner(d, d)
    q = (P + c.E * (18 * T - 30 * N)) * p**3 + c.inner(H, H) * (
        40 * c.E * p - 280 * loss
    )
    w = axis.w
    y = axis.raw(word, i, j, True)[1]
    assert convert(q) == y * (w[i] + w[j]) ** 3
    b = sum(w[k] for k in axis.I if k not in (i, j))
    results = iter(axis.residual_tests(word, row))
    assert next(results) == b**m * capped(capped(convert(P), j, b), i, b)
    for h in [i, j]:
        parts = [{} for _ in range(5)]
        for k, v in y.terms():
            parts[int(k[h])][k[:h] + (0,) + k[h + 1 :]] = v
        assert next(results) == sum(
            axis.ctx.from_dict(part)
            * sum(comb(r, l) * w[h] ** l * b ** (r - l + n) for l in range(r + 1))
            for r, part in enumerate(parts)
        )
    print("Residual check passed", word, flush=True)


if __name__ == "__main__":
    for word, row in json.loads((axis.here / "residual.json").read_text()).items():
        residual_check(word, row)
