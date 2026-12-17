"""Exact positive witnesses complementing the exclusions."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "results/code"))
from item04_caps import mvalue


def construction(b, h):
    C = {(x, y, z) for x in range(3) for y in range(b) for z in range(h)}
    C.remove((2, 0, h - 2))
    for x in range(3):
        C.remove((x, 0, h - 1))
    C.remove((2, 1, h - 1))
    # All stacks are initial intervals and meet the full bottom layer.
    assert all(z == 0 or (x, y, z - 1) in C for x, y, z in C)
    assert len(C) == 3 * b * h - 5
    # Use the vertices of the maximal full prism and the last two layers.
    corners = [(x, y, z) for x in (0, 2) for y in (0, b - 1) for z in (0, h - 3)]
    corners.extend(p for p in C if p[2] >= h - 2)
    assert mvalue(corners) + 6 * (len(corners) - len(C)) == 17
    print(len(C), "cells, excess 17")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    construction(5, 5)
    construction(7, 7)
