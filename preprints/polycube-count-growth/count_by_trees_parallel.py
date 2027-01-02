"""count_by_trees.py for one size, spread over processes.  Usage: DIMENSION N [workers=5]"""
import sys
from multiprocessing import Pool
from count_by_trees import trees, colourings, class_code


def one(job):
    adj, d = job
    return len({class_code(len(adj), e, c, d) for e, c in colourings(adj, d)})


if __name__ == "__main__":
    d, n = int(sys.argv[1]), int(sys.argv[2])
    level = next(lv for k, lv in trees(n) if k == n)
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 5) as pool:
        print(f"d={d} n={n} maximisers={sum(pool.imap_unordered(one, [(a, d) for a in level]))}")
