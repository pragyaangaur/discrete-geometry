
def test(m, a, b, c, r):
    if m == 16:
        return (
            r in (3, 4)
            or r == 5
            and a == 2
            and (b >= 3 or c == 3)
            or r == 6
            and (a == 2 and b in [2, 4] or a == 2 and b == 3 and c <= 4)
            or r == 8
            and (a, b, c) == (2, 3, 3)
        )
    if m == 17:
        return (
            r == 3
            or r in (4, 7)
            and a == 2
            and (r == 4 or b >= 3 or c == 3)
            or r == 5
            and a <= 4
            or r == 6
            and (
                (a, b, c) in [(2, 2, 5), (2, 4, 5), (3, 3, 4)]
                or (a, b) in [(2, 3), (2, 5), (3, 4)]
            )
            or r == 8
            and (a, b, c) == (2, 3, 4)
            or r == 8
            and (a, b) == (2, 4)
        )


def occ(m, n):
    for r in range(3, 9):
        k = n + r
        for a in range(2, k):
            if a * a * a > k:
                break
            if k % a:
                continue
            for b in range(a, k):
                if a * b * b > k:
                    break
                if k % (a * b):
                    continue
                c = k // (a * b)
                if test(m, a, b, c, r):
                    return True
    return False
