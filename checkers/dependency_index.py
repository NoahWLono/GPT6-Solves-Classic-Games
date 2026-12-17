"""Build and independently audit the local, sorted CHIX lookup cache."""
import argparse
from pathlib import Path
import struct

import numpy as np

NARROW = np.dtype([('key', '<u4'), ('tag', '<u4')])
WIDE = np.dtype([('key', '<u8'), ('tag', '<u4')])
CHUNK = 1 << 18


def wide_signature(magic, mode):
    if (magic, mode) in {(b'CHK2', 5), (b'CHK3', 5)}:
        return True
    if magic == b'CHK5':
        return 1 <= mode <= 3
    if magic in (b'CHK6', b'CHK7'):
        return mode <= 3
    if magic == b'CHK8':
        men, own = mode // 8, mode % 4
        return 2 <= men <= 4 and men + own <= 4
    if magic == b'CHK9':
        rm, rk, wm, wk = mode // 512, mode // 64 % 8, mode // 8 % 8, mode % 8
        return mode < 4096 and rm > 0 and wm > 0 and rm + wm >= 3 and rm + rk + wm + wk == 5
    return False


def raw_spec(path):
    with path.open('rb') as src:
        hdr = src.read(8)
    if len(hdr) != 8:
        raise ValueError('truncated source header')
    magic, mode = struct.unpack('<4sI', hdr)
    if (magic, mode) == (b'CHK1', 4):
        dt = NARROW
    elif wide_signature(magic, mode):
        dt = WIDE
    else:
        raise ValueError('unexpected source magic/material')
    size = path.stat().st_size - 8
    if not size or size % dt.itemsize:
        raise ValueError('invalid source length')
    return hdr, dt, size // dt.itemsize


def build(source, dest):
    hdr, dt, count = raw_spec(source)
    if source.resolve() == dest.resolve():
        raise ValueError('source and index must differ')
    records = np.fromfile(source, dtype=dt, count=count, offset=8)
    records.sort(order='key')
    temp = dest.with_name(dest.name + '.new')
    with temp.open('xb') as out:
        out.write(b'CHIX' + hdr)
        for i in range(0, count, CHUNK):
            records[i:i + CHUNK].astype(WIDE, copy=False).tofile(out)
    temp.replace(dest)


def audit(source, dest):
    hdr, dt, count = raw_spec(source)
    with dest.open('rb') as inp:
        if inp.read(12) != b'CHIX' + hdr:
            raise ValueError('mismatched index header')
    if dest.stat().st_size != 12 + count * WIDE.itemsize:
        raise ValueError('mismatched index count or alignment')
    disk = np.memmap(dest, dtype=WIDE, mode='r', offset=12, shape=(count,))
    raw = np.memmap(source, dtype=dt, mode='r', offset=8, shape=(count,))
    keys = np.ascontiguousarray(disk['key'])
    if np.any(keys[1:] <= keys[:-1]) or keys[0] == 0:
        raise ValueError('index keys not strictly increasing')
    seen = np.zeros(count, dtype=np.bool_)
    for i in range(0, count, CHUNK):
        r = raw[i:i + CHUNK]
        where = np.searchsorted(keys, r['key'])
        if (np.any(where >= count) or np.any(keys[where] != r['key'])
                or np.any(disk['tag'][where] != r['tag']) or np.any((r['tag'] & 3) == 3)):
            raise ValueError('index changed key, outcome, or rank')
        seen[where] = True
    if not np.all(seen):
        raise ValueError('index misses a key from the certificate')
    print(f'audited {count:,} keys and outcome/rank words')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('build', 'audit'))
    parser.add_argument('source', type=Path)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    if args.mode == 'build':
        build(args.source, args.dest)
    else:
        audit(args.source, args.dest)
