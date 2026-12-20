"""Compare all last-three boards with the four-checker projection."""
from contextlib import closing
from hashlib import sha256
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import lzma
import struct
import sys

from factor_query import PackedPolicy, D
from lone import Chart
from query import encode


def cross(db):
    if db.n != 4:
        raise ValueError('requires four checkers')
    c = Chart()
    for (x, y), q in c.single.items():
        lo, hi = db.value(db.index((x,), (y,)))
        if not lo <= q <= hi:
            raise ValueError(('one live', x, y))
    print('exact one-checker equities contained', len(c.single), flush=True)

    sides = sorted(combinations_with_replacement(range(26), 3), key=lambda x: x[::-1])
    ids = [encode(x, 4) for x in sides]
    if any(db.sides[i] != (0,)+s for i, s in zip(ids, sides)):
        raise ValueError('embedding')
    with lzma.open('certs/lift-single3.xz', 'rt') as f:
        points = dict(tuple(map(int, line.split())) for line in f)
    deny = [sum(1 << p for p in db.blocked[i]) for i in ids]
    occ = [sum(1 << p for p in set(s) if 0 < p < 25) for s in sides]
    i = checked = common = inside = same = 0
    digest = sha256()
    m = comb(28, 3)
    fields = struct.Struct('<qq')
    for path in sorted(Path('certs').glob('single3.??.xz')):
        data = lzma.decompress(path.read_bytes())
        digest.update(data)
        for left, right in fields.iter_unpack(data):
            x, y = divmod(i, m)
            if x and y and not deny[x] & occ[y]:
                k = ids[x]*db.m + ids[y]
                l, h = db.base(k)
                same += l == left and h == right
                inside += l >= left and h <= right
                if k in db.refined:
                    l = h = l*D + db.refined[k]
                    common += i in points
                else:
                    l, h = l*D, h*D
                if i in points:
                    left = right = left*D + points[i]*36**2
                else:
                    left, right = left*D, right*D
                if not (l <= right and left <= h):
                    raise ValueError(('disjoint intervals', i, k))
                checked += 1
            i += 1
    if (checked != 7953353 or i != m*m or
            digest.hexdigest() != Path('certs/single3.sha256').read_text().split()[0]):
        raise ValueError('coverage or digest')
    print('embedded last-three', checked, 'same raw', same, 'inside earlier', inside,
          'identical exact corrections', common)


if __name__ == '__main__':
    with closing(PackedPolicy(sys.argv[1])) as db:
        cross(db)
