"""Build and round-trip audit a direct-address cache for the CHK7 seed.

One byte per state, indexed by man pairing, colex king triple, and turn.
Outputs are performance caches, not inputs to the Lean certificate checker.
"""
import argparse
from pathlib import Path
import struct

import numpy as np

TRIPLES = 30 * 29 * 28 // 6
COUNT = 2 * (28 * 28 - 24) * TRIPLES
CHUNK = 256 * 1024
ROWS = np.dtype([("key", "<u8"), ("tag", "<u4")])


def dense_index(keys):
    x = keys >> np.uint64(1)
    rm = np.full(x.shape, 32, dtype=np.int64)
    wm = np.full(x.shape, 32, dtype=np.int64)
    kings = np.full(x.shape + (5,), 32, dtype=np.int64)
    previous = np.full(x.shape, 32, dtype=np.int64)
    for i in range(5):
        code = x & np.uint64(3)
        sq = ((x >> np.uint64(2)) & np.uint64(31)).astype(np.int64)
        if np.any(sq >= previous):
            raise ValueError("Noncanonical square order")
        previous = sq
        rm = np.minimum(rm, np.where(code == 0, sq, 32))
        wm = np.minimum(wm, np.where(code == 2, sq, 32))
        kings[:, i] = np.where(code == 3, sq, 32)
        x >>= np.uint64(7)
    kings.sort(axis=1)
    if (np.any(x != 1) or np.any(rm >= 28) or np.any(wm >= 32)
            or np.any(wm < 4) or np.any(kings[:, 2] >= 32)
            or np.any(kings[:, 3] != 32)):
        raise ValueError("Invalid packed seed layout")
    kings = kings[:, :3]
    adjusted = kings - (kings > rm[:, None]) - (kings > wm[:, None])
    a, b, c = adjusted.T
    combo = a + b*(b-1)//2 + c*(c-1)*(c-2)//6
    man_pair = 28*rm - np.maximum(0, rm-4) + wm-4 - ((rm >= 4) & (wm > rm))
    return 2 * (TRIPLES*man_pair + combo) + (keys & np.uint64(1)).astype(np.int64)


def input_rows(path):
    with path.open("rb") as f:
        if f.read(8) != struct.pack("<4sI", b"CHK7", 0):
            raise ValueError("Invalid CHK7 seed header")
    if path.stat().st_size != 8 + COUNT*ROWS.itemsize:
        raise ValueError("Invalid CHK7 seed length")
    return np.memmap(path, dtype=ROWS, offset=8, mode="r")


def build(rows, dest):
    packed = np.full(COUNT, 255, dtype=np.uint8)
    for first in range(0, COUNT, CHUNK):
        part = rows[first:first + CHUNK]
        indices = dense_index(part["key"])
        tags = part["tag"]
        if np.any(tags >= 255) or np.any((tags & 3) == 3):
            raise ValueError("Rank or outcome does not fit packed seed")
        packed[indices] = tags
    if np.any(packed == 255):
        raise ValueError("Collision or a missing packed address")
    tmp = dest.with_name(dest.name + ".new")
    with tmp.open("xb") as f:
        packed.tofile(f)
    tmp.replace(dest)


def audit(rows, dest):
    if dest.stat().st_size != COUNT:
        raise ValueError("Invalid packed seed length")
    packed = np.memmap(dest, dtype=np.uint8, mode="r")
    observed = np.zeros(COUNT, dtype=np.bool_)
    for first in range(0, COUNT, CHUNK):
        part = rows[first:first+CHUNK]
        indices = dense_index(part["key"])
        if np.any(packed[indices] != part["tag"]):
            raise ValueError(f"Wrong packed rating in rows starting at {first}")
        observed[indices] = True
    if not np.all(observed):
        raise ValueError("Packed addresses are not surjective")
    print(f"Round-tripped {COUNT:,} outcomes and ranks in {COUNT:,} bytes.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("build", "audit"))
    cli.add_argument("seed", type=Path)
    cli.add_argument("cache", type=Path)
    a = cli.parse_args()
    if a.seed.resolve() == a.cache.resolve():
        raise ValueError("Source and destination must differ")
    rows = input_rows(a.seed)
    (build if a.mode == "build" else audit)(rows, a.cache)
