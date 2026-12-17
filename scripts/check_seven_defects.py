"""Independent FLINT replay from Paper 142's list through Paper 147."""

from itertools import combinations, permutations, product
from math import prod
from fractions import Fraction
from pathlib import Path
import gzip
import json
from flint import fmpz_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions")
base = Path(__file__).resolve().parents[1] / "preprints"
I = range(7)
triples = list(combinations(I, 3))


def blade(indices):
    return sum(1 << i for i in indices)


def sign(i, j):
    return (-1) ** sum((j & ((1 << k) - 1)).bit_count() for k in I if i >> k & 1)


def plus(*terms):
    out = {}
    for t in terms:
        for i, x in t.items():
            out[i] = out.get(i, 0) + x
    return {i: x for i, x in out.items() if x}


def strip(A, i):
    bit = 1 << i
    return {j ^ bit: sign(bit, j) * x for j, x in A.items() if j & bit}


def scalar(A, B, metric):
    return sum(x * B[i] * metric[i] for i, x in A.items() if i in B)


def mul(A, B, metric=None):
    out = {}
    for i, x in A.items():
        for j, y in B.items():
            if metric is None and i & j:
                continue
            v = sign(i, j) * x * y
            if i & j:
                v *= (-1) ** ((i & j).bit_count()) * metric[i & j]
            out[i ^ j] = out.get(i ^ j, 0) + v
    return {i: x for i, x in out.items() if x}


def exact(x, k):
    y = x // k
    assert y * k == x
    return y


def invariants(A, w):
    metric = [prod(w[i] for i in I if b >> i & 1) for b in range(128)]
    sq = mul(A, A, metric)
    N = sq.pop(0)
    assert N == scalar(A, A, metric)
    assert all(i.bit_count() == 4 for i in sq)
    Q = {i: exact(v, 2) for i, v in sq.items()}
    links = [strip(A, i) for i in I]
    # Coordinate contractions omit sqrt(w_i), restored in the trace.
    tr = sum(
        w[i] * w[j] * scalar(links[i], links[j], metric) ** 2
        for i, j in product(I, repeat=2)
    )
    D = exact(3 * N * N - tr + 2 * scalar(Q, Q, metric), 6)
    cube = mul(mul(Q, Q, metric), Q, metric).get(0, 0)
    b = [[exact(mul(mul(x, y), A).get(127, 0), 3) for y in links] for x in links]
    return N, D, cube, b


ctx = fmpz_mpoly_ctx.get(tuple("abcdefg"))
w = ctx.gens()
a, b, c, d, e, f, g = w


def elem(k):
    return sum(prod(z) for z in combinations(w, k))


E = elem(3)
B = elem(1) * elem(5)
C = elem(1) ** 2 * elem(7)


def test(word, mode):
    assert len(word) == 35 and set(word) <= set("012") and mode in range(1, 7)
    A = {blade(u): int(digit) - 1 for u, digit in zip(triples, word) if digit != "1"}
    N, D, cube, H = invariants(A, w)
    norm = prod(w) * sum(H[i][j] ** 2 * w[i] * w[j] for i, j in product(I, repeat=2))
    missing = E - N
    p = D + E * missing - B
    pos = ctx.from_dict({k: v for k, v in p.terms() if v > 0})
    J24 = 8 * cube + 19 * norm
    if mode >= 3:
        i, j = next(
            (i, j) for i, j in combinations(I, 2) if H[i][i] * H[j][j] < H[i][j] ** 2
        )
        # Schur complement of one indefinite principal block.
        u, v, z = H[i][i], H[i][j], H[j][j]
        for r, s in product(I, repeat=2):
            assert (u * z - v * v) * H[r][s] == H[r][i] * (
                z * H[i][s] - v * H[j][s]
            ) + H[r][j] * (u * H[j][s] - v * H[i][s])
        trace2 = prod(w) * sum(w[i] * H[i][i] for i in I) ** 2
        J24 = 8 * cube + 24 * norm - 30 * trace2
    Z = 24 * (E * p + C - missing * B) - J24
    if mode in (1, 3):
        return 7 * Z - 24 * E * pos
    result = 6 * E * Z - 168 * B * pos
    if mode in (5, 6):
        h = (
            2 * (d + e) * ((b + c) * f - d * e)
            if mode == 6
            else 2 * (c + d + e) * (b * f - c * d - c * e - d * e) + c * d * e
        )
        result -= 36 * a * f**2 * g**3 * h**2
    return result


def squares(P):
    coeff = {k: int(v) for k, v in P.terms()}
    count = 0
    for k in sorted(
        (k for k, v in coeff.items() if v < 0), key=lambda k: (coeff[k], k[::-1])
    ):
        while coeff[k] < 0:
            best = 0
            for j in I:
                for i in range(j):
                    if not k[i] or not k[j]:
                        continue
                    x, y = (
                        tuple(m + s * ((r == i) - (r == j)) for r, m in enumerate(k))
                        for s in (1, -1)
                    )
                    cap = min(coeff.get(x, 0), coeff.get(y, 0))
                    if cap > best:
                        best, l, r = cap, x, y
            assert best > 0
            n = min(best, (1 - coeff[k]) // 2)
            coeff[k] += 2 * n
            coeff[l] -= n
            coeff[r] -= n
            count += 1
    assert min(coeff.values()) >= 0
    return count


def unpack(k):
    assert type(k) is int and 0 <= k < 16**7
    return tuple((k >> (4 * i)) % 16 for i in I)


def amgm(P, groups):
    coeff = {k: int(v) for k, v in P.terms()}
    for idx, scale, terms in groups:
        k = unpack(idx)
        assert type(scale) is int and scale > 0
        mass = 0
        moment = [0] * 7
        for slot, amount in terms:
            assert type(amount) is int and amount > 0
            t = unpack(slot)
            mass += amount
            for i in I:
                moment[i] += amount * t[i]
            coeff[t] -= Fraction(amount, scale)
        assert mass > 0 and moment == [mass * j for j in k]
        coeff[k] += Fraction(mass, scale)
    assert min(coeff.values()) >= 0


def read(path):
    with gzip.open(base / path) as src:
        return json.load(src)


def replay():
    pairs = read("paired-links/remaining.json.gz")
    words = read("seven-spatial-cuts/remaining.json.gz")["ternary"]
    active = {i for _, i in pairs}
    assert (len(pairs), len(active)) == (2235, 1470)
    count = 0
    for i, m in read("clifford-defect/tests.json.gz"):
        assert m in (1, 2)
        count += squares(test(words[i], m))
        active.remove(i)
    assert count == 2158 and len(active) == 173
    assert [r for r in pairs if r[1] in active] == read(
        "clifford-defect/remaining.json.gz"
    )
    print("Paper 145 passes", count, "square subtractions", flush=True)
    count = 0
    for i, m, groups in read("rank-two-defect/amgm.json.gz"):
        amgm(test(words[i], m), groups)
        count += len(groups)
        active.remove(i)
    assert count == 2273 and active == {13005}
    assert (
        [r for r in pairs if r[1] in active]
        == read("rank-two-defect/remaining.json.gz")
        == [[28530, 13005]]
    )
    print("Paper 146 passes", count, "AM-GM groups", flush=True)
    last_square(words[13005])
    localization(words[13005])


def last_square(word):
    """Section 9. Compute X from the principal minors in the original coordinates."""
    assert word == "11112112212222220000000002220000000"
    form = {blade(t): int(digit)-1 for t, digit in zip(triples, word) if digit != "1"}
    _, _, _, H = invariants(form, w)
    X = prod(w) * sum(
        w[i] * w[j] * (H[i][j]**2 - H[i][i] * H[j][j])
        for i, j in combinations(I, 2)
    )
    s, t, q = c+d+e, c*d+c*e+d*e, c*d*e
    assert X == prod(w) * ((b+s+f+g)*(a+b+g) - (b+g)**2)
    improved = test(word, 4) + 72 * E * X
    residual = improved - 9*a*f**2*g**3 * (4*s*(b*f-t) + 3*q)**2
    assert len(residual) == 4351 and min(residual.coeffs()) == 72
    print("Class 13005 passes the single-square test.", flush=True)
    return residual


def localization(word):
    assert word == "11112112212222220000000002220000000"
    s = c + d + e
    t = c * d + d * e + c * e
    q = c * d * e
    x = a * f
    y = b * f
    lower = (
        144
        * a
        * f**2
        * g**2
        * (
            (f + g) * s * t * (s * t - q)
            + g * s * y * (q - 2 * s * t + s * (x + y) + s * s * b)
        )
    )
    diff = test(word, 4) - lower
    assert len(diff) == 4319 and min(diff.coeffs()) > 0
    print("Paper 147 localization passes", flush=True)


def frame():
    """Compare both final trace expansions directly with the original defect."""
    a, h, *variables = fmpz_mpoly_ctx.get(tuple("u" + str(i) for i in range(20))).gens()
    head, tail = range(3), range(3, 7)
    A = {
        blade([i, j, k]): variables.pop()
        for i in head
        for j, k in combinations(tail, 2)
    }
    B = {56: h}
    K = {7: 1}
    V = {120: 1}
    F = plus({7: a}, A, B)
    N, D, cube, b = invariants(F, [1] * 7)
    metric = [1] * 128

    def times(*terms):
        v = {0: 1}
        for t in terms:
            v = mul(v, t, metric)
        return v

    def tau(*terms):
        return times(*terms).get(0, 0)

    def scale(s, t):
        return {i: s * x for i, x in t.items()}

    def half(t):
        return {i: exact(x, 2) for i, x in t.items()}

    U = a * a
    S = tau(A, A)
    P = times(K, A)
    R = half(plus(times(A, A), {0: -S}))
    C = half(plus(times(A, B), times(B, A)))
    assert N == U + S + h * h and times(P, P) == plus({0: S}, scale(2, R))
    W = [[mul(strip(A, i), strip(A, j))[120] for j in head] for i in head]
    H = {(i, j): exact(b[i][j], a) for i in head for j in tail}
    assert all(b[i][j] == a * W[i][j] for i in head for j in head)
    trace = sum(W[i][i] for i in head)
    norm = sum(x * x for row in W for x in row)
    CC = times(C, C)
    assert CC[0] == sum(x * x for x in H.values()) and 120 not in CC
    nonconstant = {k: x for k, x in CC.items() if k}
    assert scalar(nonconstant, nonconstant, metric) == 4 * sum(
        (H[i, k] * H[j, l] - H[i, l] * H[j, k]) ** 2
        for i, j in combinations(head, 2)
        for k, l in combinations(tail, 2)
    )
    defect3 = 3 * U * (D - U * (N - U)) - cube
    first = plus({0: 3 * U}, scale(3 * a, P), R)
    second = plus({0: U}, scale(-a, P), scale(-1, R))
    assert 2 * defect3 == 3 * U * (norm - trace**2) - 2 * tau(first, R, R) + 6 * tau(
        second, C, C
    )
    r = R[120]
    T = plus(R, {120: -r})
    n = sum(b[i][i] for i in tail)
    assert 2 * r == -trace and 2 * tau(P, V, T) == -3 * n
    assert not tau(T) and not tau(P) and not tau(V, T)
    assert times(P, V) == times(V, P) and times(R, V) == times(V, R)
    m = sum(b[i][j] ** 2 - b[i][i] * b[j][j] for i, j in combinations(I, 2) if i < 3)
    full = sum(b[i][i] for i in I)
    assert 4 * defect3 + 3 * full**2 == 12 * m - 4 * tau(
        plus(first, scale(2 * r, V)), T, T
    ) + 3 * n**2 - 12 * tau(plus(scale(a, P), T), C, C)
    print("Both final defect expansions agree in twenty indeterminates", flush=True)


def contraction():
    # Verify the change of middle basis before using the adapted coframe.
    original_X = {1 << i: 1 for i in range(1, 7)}
    original_R = {4: 1, 8: 1, 16: 1}
    area = {12: 1, 20: -1, 24: -1}
    metric = [prod(w[i] for i in I if key >> i & 1) for key in range(128)]
    assert scalar(area, area, metric) == w[2] * w[3] + w[2] * w[4] + w[3] * w[4]
    volume = mul(original_R, area)
    assert scalar(volume, volume, metric) == w[2] * w[3] * w[4]
    original_Z = {1: -1, 2: 1, 64: 1}
    original = plus(
        mul(original_X, area),
        mul(mul(original_Z, original_R), {32: -1}),
        mul(mul(original_X, original_Z), {64: 1}),
    )
    assert (
        "".join(str(1 + original.get(blade(t), 0)) for t in triples)
        == "11112112212222220000000002220000000"
    )

    # Orthogonal covectors A,B,R,sqrt(p) H1,sqrt(q/p) H2,F,G.
    ring = fmpz_mpoly_ctx.get(tuple("rvjhkabfgpq"))
    r, v, j, h, k, a, b, f, g, p, q = ring.gens()
    directions = [-v, -j, r, p * h, k, v - r, j - v]
    X = {2: 1, 4: 1, 32: 1, 64: 1}
    Z = {1: -1, 2: 1, 64: 1}
    R = {4: 1}
    V = {4: 1, 32: 1}
    area = {12: 1, 24: 1}
    phi = plus(
        mul(X, area),
        {i: -x for i, x in mul(mul(Z, R), V).items()},
        mul(mul(X, Z), {64: 1}),
    )
    assert (
        sum(X.get(1 << i, 0) * directions[i] for i in I)
        == sum(Z.get(1 << i, 0) * directions[i] for i in I)
        == 0
    )
    skew = plus(*[{m: x * directions[i] for m, x in strip(phi, i).items()} for i in I])
    square = {i: exact(x, 2) for i, x in mul(skew, skew).items()}
    assert not mul(square, skew)

    def norm(A):
        d = [a, b, 1, p, q, f, g]
        return exact(
            sum(
                x * x * prod(d[i] for i in I if m >> i & 1) * (1 if m & 16 else p)
                for m, x in A.items()
            ),
            p,
        )

    M = norm(skew)
    kept = norm({m: x for m, x in square.items() if m & 8})
    assert kept == p * (r - k) ** 2 * (
        a * (b + g) * ((r - v) ** 2 + f * r * r) + (a + b + g) * f * v * v
    )
    # Pull the contraction norm into the reciprocal variables and polarize
    # by differentiating. Only M involves positive powers of f or g.
    c = fmpz_mpoly_ctx.get(tuple("YFGxytqrvjhk"))
    Y, F, G, x, y, t, Q, *coords = c.gens()

    def substitute(key):
        i, j, k, l, m, A, B, C, D, H, J = key
        assert C <= 1 and D <= 1
        return (0, 1 + A + B - C, 1 - D, A, B, 0, J, i, j, k, l, m), H

    scaled = c.constant(0)
    for key, coeff in M.terms():
        powers, power = substitute(key)
        scaled += c.from_dict({powers: coeff}) * (t - Q) ** power
    r, v, j, h, k = coords
    a, b, p = x * F, y * F, t - Q
    D = (1 + F) * (1 + a * F**2)
    K = Y * (D - a * p * F * G)
    n0 = r * r + F * (v - r) ** 2 + G * (j - v) ** 2 + p * h * h
    form = K * n0 - D * scaled + 2 * a * p * F * G * (1 + F) * r * (r - k)
    # n0 omits v²/a, j²/b and p k²/q. Restore after row scaling.
    small = fmpz_mpoly_ctx.get(tuple("YFGxytq"))
    matrix = []
    for i, s in enumerate((1, a, b, 1, Q)):
        row = []
        for j in range(5):
            entry = exact(form.derivative(7 + i).derivative(7 + j) * s, 2)
            if i >= 3:
                entry = exact(entry, p)
            if i == j and i in (1, 2, 4):
                entry += K
            row.append(entry.project_to_context(small))
        matrix.append(row)
    # Leibniz formula, no packed exponents.
    det = sum(
        (-1) ** sum(u > v for u, v in combinations(perm, 2))
        * prod(matrix[i][j] for i, j in enumerate(perm))
        for perm in permutations(range(5))
    )
    Y, F, G, x, y, t, q = small.gens()
    # Coefficients of FG prod(1+w_i z) read off a univariate product.
    ext = small.append_gens("z")
    _, f, g, x0, y0, t0, q0, z = ext.gens()
    generating = (
        (f + z)
        * (g + z)
        * (1 + x0 * f * z)
        * (1 + y0 * f * z)
        * (1 + z + t0 * z * z + q0 * z**3)
    )

    def elementary_scaled(n):
        return small.from_dict(
            {key[:-1]: v for key, v in generating.terms() if key[-1] == n}
        )

    s, E, B, C = map(elementary_scaled, (1, 3, 5, 7))
    cubic = Y**3 - E * Y**2 + s * B * Y - s * s * C
    rem = det % cubic
    assert (len(det), len(rem)) == (45126, 166687)
    p = t - q
    leading = (
        x
        * F**2
        * G
        * Y**2
        * (F * ((y - p) ** 2 + 2 * q * p + x * (y - p)) + G * (t * t - q * q))
    )
    tail = rem - leading
    total = Fraction()
    for (l, i, j, u, v, m, n), coef in tail.terms():
        assert l <= 2 and j >= 1 and u >= 1 and i + j >= 5 and u + v + m + n >= 3
        if coef < 0:
            total -= Fraction(
                int(coef),
                int(
                    250 ** (i + j - 5)
                    * 200 ** (j + u - 2)
                    * 3 ** (u + v + m + n - 3)
                    * 9**n
                ),
            )
    assert total < 13
    print(
        "Contraction, exterior square, determinant and cubic pass. Tail constant below 13",
        flush=True,
    )
    return det, rem


def link_polynomial(word, mask):
    A = {blade(t): int(d) - 1 for t, d in zip(triples, word) if d != "1"}
    subset = [i for i in I if abs(mask) >> i & 1]

    def dot(poly):
        return sum(poly.derivative(i) for i in subset)

    Q, V, W = map(dot, (E, B, C))
    R, P = 0, 0
    for i in subset:
        link = strip(A, i)
        R += sum(
            w[j] * w[k]
            for j, k in combinations(I, 2)
            if i not in (j, k) and blade((j, k)) not in link
        )
        if mask < 0:
            # The exterior square of the link gives twice each four-index Pfaffian.
            for key, value in mul(link, link).items():
                P += exact(value, 2) ** 2 * prod(w[j] for j in I if key >> j & 1)
    neg = ctx.from_dict({k: v for k, v in (Q - 2 * R).terms() if v < 0})
    pos = ctx.from_dict({k: v for k, v in (3 * R - 2 * Q).terms() if v > 0})
    K = (
        36 * ((R * E - V) * E**2 + (W + (Q - 2 * R) * B) * E)
        + 6 * neg * B * E
        + (49 * (3 * R - 2 * Q) - 13 * pos) * C
    )
    return K if mask > 0 else elem(2) * K + P * (36 * E**3 - 84 * B * E + 108 * C)


def paired(word):
    A = {blade(t): int(d) - 1 for t, d in zip(triples, word) if d != "1"}
    for i, j in combinations(I, 2):
        left, right = strip(A, i), strip(A, j)
        if len(strip(left, j)) >= 3:
            continue
        # Restrict each contraction to the complement of both directions.
        for s in (-1, 1):
            if all(
                left.get(blade(uv), 0) == s * right.get(blade(uv), 0)
                for uv in combinations(set(I) - {i, j}, 2)
            ):
                return True
    return False


def links():
    pairs = read("weighted-reattachment/remaining.json.gz")
    words = read("seven-spatial-cuts/remaining.json.gz")["ternary"]
    masks = read("link-derivatives/masks.json.gz")
    assert all(len(word) == 35 and set(word) <= set("012") for word in words)
    assert len(masks) == len(words) == 22129 and len(pairs) == 8742
    active = {i for _, i in pairs}
    assert len(active) == 5118 and all(0 <= i < len(words) for i in active)
    count = 0
    for i, mask in enumerate(masks):
        assert type(mask) is int and abs(mask) < 128
        if mask:
            assert len(words[i]) == 35 and set(words[i]) <= set("012")
            count += squares(link_polynomial(words[i], mask))
            active.remove(i)
    assert count == 276 and len(active) == 1944
    pairs = [r for r in pairs if r[1] in active]
    assert pairs == read("link-derivatives/remaining.json.gz")
    print("Paper 143 passes", count, "square subtractions", flush=True)
    active = {i for i in active if not paired(words[i])}
    assert [r for r in pairs if r[1] in active] == read(
        "paired-links/remaining.json.gz"
    )
    print("Paper 144 passes", len(active), "surviving classes", flush=True)


if __name__ == "__main__":
    links()
    frame()
    replay()
    contraction()
