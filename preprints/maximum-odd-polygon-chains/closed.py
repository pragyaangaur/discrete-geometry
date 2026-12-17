"""Normalized maximizing offsets for the explicit cases of Paper 036 and odd k >= 64 n^(3/2)."""
from fractions import Fraction


def offsets(n, k):
    """Return the formula for residue k. The caller checks the size bound."""
    if n < 3 or k % 2 == 0:
        raise ValueError("n >= 3 and odd k required")
    if n % 2 == 0:
        e = n - k % (2*n)
        if abs(e) != 1:
            raise ValueError("For even n use k congruent to n +/- 1 modulo 2n")
        return [tuple(Fraction(e*i, n) for i in range(n-1)) +
                (Fraction(e*(n-2), 2*n),)]
    residues = [d * (n-k) % (2*n) for d in range(1, n)]
    answers = []
    for sign in ([-1, 1] if 0 in residues else [1]):
        u = [Fraction(x-n, n) if x else Fraction(sign) for x in residues] + [0]
        answers.append(tuple(a-u[0] for a in u))
    return sorted(answers)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("k", type=int, nargs="?")
    args = parser.parse_args()
    if args.test:
        if not __debug__:
            raise RuntimeError("Enable assertions")
        import eventual
        for n in (4,6,8,10):
            for k in (n-1,n+1):
                assert offsets(n,k) == sorted(eventual.solve(n,k)), (n,k)
            print("Passed both progressions for n =", n)
        for n in range(3, 10, 2):
            for k in range(1, 2*n, 2):
                assert offsets(n,k) == sorted(eventual.solve(n,k)), (n,k)
                assert len(eventual.classes(offsets(n,k))) == 1
            print("Passed all odd residues for n =", n)
    elif args.n is None or args.k is None or args.k <= 0 or args.k**2 < 4096*args.n**3:
        parser.error("provide n and k with k >= 64 n^(3/2)")
    else:
        for row in offsets(args.n, args.k):
            print(*row)
