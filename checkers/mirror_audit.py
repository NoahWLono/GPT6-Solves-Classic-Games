"""Compare independently generated five-piece certificates under rotation.

This diagnostic checks every outcome and rank but is not a proof of symmetry.
Use the Lean checker on each table, regardless of this result.
"""
import argparse
import struct
from pathlib import Path

import numpy as np


def read(path, magic, material):
    with path.open("rb") as file:
        expected = struct.pack("<4sI", magic, material)
        if file.read(8) != expected:
            raise ValueError(f"Unexpected signature in {path}")
    return np.memmap(path, dtype=[("key", "<u8"), ("rating", "<u4")], offset=8, mode="r")


def swap(keys, pieces=5):
    x = keys >> np.uint64(1)
    out = np.ones(x.shape, dtype=np.uint64)
    for _ in range(pieces):
        word = x & np.uint64(127)
        out = (out << np.uint64(7)) | (((np.uint64(31) - (word >> np.uint64(2))) << np.uint64(2))
                                      | ((word & np.uint64(3)) ^ np.uint64(2)))
        x >>= np.uint64(7)
    if np.any(x != 1):
        raise ValueError("Bad sentinel in source")
    return (out << np.uint64(1)) | ((keys & np.uint64(1)) ^ np.uint64(1))


def compare(red, white, pieces=5):
    if len(red) != len(white):
        raise ValueError("Row counts differ")
    order = np.argsort(white["key"])
    keys, ratings = white["key"][order], white["rating"][order]
    if np.any(keys[1:] <= keys[:-1]):
        raise ValueError("Duplicate key in white table")
    seen = np.zeros(len(white), dtype=np.bool_)
    for first in range(0, len(red), 250_000):
        src = red[first:first + 250_000]
        mapped = swap(src["key"], pieces)
        ix = np.searchsorted(keys, mapped)
        if np.any(ix == len(keys)) or np.any(keys[ix] != mapped):
            raise ValueError(f"Missing rotated key in rows starting at {first}")
        if np.any(ratings[ix] != src["rating"]):
            raise ValueError(f"Wrong rotated outcome or rank in rows starting at {first}")
        seen[ix] = True
    if not np.all(seen):
        raise ValueError("Red certificate does not cover every rotated white key")
    return len(red)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("own_kings", type=int, choices=range(4))
    parser.add_argument("red", type=Path)
    parser.add_argument("white", type=Path)
    parser.add_argument("--two-man", action="store_true", help="Compare CHK7 mode r with mode 3-r.")
    parser.add_argument("--same-men", type=int, choices=(2,3,4), help="Compare CHK8 red and white modes for this man count.")
    parser.add_argument("--multi-men", type=str, help="Compare a CHK9 material tuple (four digits) with its colour swap.")
    parser.add_argument("--six-kings", action="store_true", help="Compare CK10 mode 1 with mode 5.")
    a = parser.parse_args()
    if a.six_kings:
        left = read(a.red, b"CK10", 1)
        right = read(a.white, b"CK10", 5)
    elif a.multi_men is not None:
        s = tuple(map(int, a.multi_men))
        if len(s) != 4 or not all(0 <= i < 8 for i in s):
            raise ValueError("invalid CHK9 material tuple")
        mode = lambda shape: sum(x * f for x,f in zip(shape,(512,64,8,1)))
        left = read(a.red, b"CHK9", mode(s))
        right = read(a.white, b"CHK9", mode(s[2:]+s[:2]))
    elif a.same_men is not None:
        left = read(a.red, b"CHK8", 8*a.same_men+a.own_kings)
        right = read(a.white, b"CHK8", 8*a.same_men+4+a.own_kings)
    elif a.two_man:
        left = read(a.red, b"CHK7", a.own_kings)
        right = read(a.white, b"CHK7", 3-a.own_kings)
    else:
        left = read(a.red, b"CHK3" if a.own_kings == 0 else b"CHK5", a.own_kings or 5)
        right = read(a.white, b"CHK6", a.own_kings)
    print(f"Matched {compare(left, right, 6 if a.six_kings else 5):,} rotated keys, outcomes and ranks.")
