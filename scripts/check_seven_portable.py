"""Replay the direct ternary certificates using only the standard library and paper modules."""

import runpy, sys, gzip, json
from pathlib import Path
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions.")
base = Path(__file__).resolve().parents[1] / "preprints"


def load(p):
    sys.path.insert(0, str(base / p))
    return runpy.run_path(str(base / p / "verify.py"))


rank = load("rank-two-defect")
clifford = load("clifford-defect")
links = load("link-derivatives")
pairs = load("paired-links")
arc = load("signed-arc-mixtures")
binary = load("subdivision-mixtures")
words = json.load(gzip.open(base / "seven-spatial-cuts/remaining.json.gz"))["ternary"]
entries = json.load(gzip.open(base / "final-array/direct.json.gz"))
assert len(words) == 22129 and all(
    len(word) == 35 and set(word) <= set("012") for word in words
)
rank["verify_normal"]()
clifford["verify_normal"]()
count = Counter()
for i, (word, (kind, *args)) in enumerate(zip(words, entries, strict=True)):
    if kind == "mean":
        m, groups = args
        rank["certify"](rank["polynomial"](word, m), m, groups)
    elif kind == "square":
        (m,) = args
        assert m in (1, 2, 3, 4)
        p = rank["polynomial"](word, m)
        clifford["certify"](p)
    elif kind == "pair":
        assert pairs["obstruction"](word) is not None
    elif kind == "link":
        (m,) = args
        assert type(m) is int and 0 < abs(m) < 128
        links["check"](links["polynomial"](word, abs(m), m < 0))
    elif kind == "mixture":
        if len(args[0][0][1]) == 7:
            arc["mixture"](word, args[0])
        else:
            binary["verify"](word, args[0])
    else:
        assert kind == "contraction" and i == 13005 and rank["last_word"]() == word
    count[kind] += 1
    if i % 1000 == 0:
        print(i, count, flush=True)
assert count == Counter(
    pair=4972, link=3222, square=13696, mean=231, mixture=7, contraction=1
)
sys.path.insert(0, str(base / "final-array"))
runpy.run_path(str(base / "final-array/verify.py"), run_name="__main__")
print("Verified direct certificates with the paper implementations.", count)
