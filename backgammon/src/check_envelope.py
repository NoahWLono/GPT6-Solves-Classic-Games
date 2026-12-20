"""Independent local verifier for DS-envelope-v1.

Does not import the search. Recognizes a subset of the claims accepted
by DoubleSix.Envelope. Checkpoints are canonical integer text.
"""
from argparse import ArgumentParser
from pathlib import Path


def decode(text):
    fields = text.split(',')
    if len(fields) not in (1, 5) or not all(u.isascii() and u.isdecimal() for u in fields):
        raise ValueError('invalid field list')
    return tuple(map(int, fields)) + (0,)*(5-len(fields))


def valid(values, scale, i, j, claim):
    v, x, y, a, b = claim
    if v > scale:
        return False
    if b == 0:
        if x or y:
            return False
        if a:
            if not (1 < j <= i <= 2**a and 2*v <= scale):
                return False
            for k in range(a):
                for award in (1, 2, 3):
                    q = award*2**k
                    if 2*v > values[max(0, i-q)][j]+values[i][max(0, j-q)]:
                        return False
            return True
        if v == 0 or i == 0 or (0 < i <= j and 2*v <= scale):
            return True
        if j == 1 and v*2**i <= scale:
            return True
        if i == 1 and j > 0:
            p = 2**(1+(max(0, j-3)+5)//6)
            if p*v <= (p-1)*scale:
                return True
        return j > 0 and v <= values[i][j-1]
    if min(i, j) < 2 or a > b or (a == 0 and x != y) or not (y <= x and 2*v <= x+y):
        return False
    d = values[i][j-1]
    return (x <= values[i-1][j] and y <= values[i][max(0, j-3)]
            and b*(x-d) <= a*(values[i-2][j]-d)
            and b*(y-d) <= a*(values[i][max(0, j-6)]-d))


def verify(src):
    version, top, precision = next(src).split()
    if version != 'DS-envelope-v1':
        raise ValueError('unsupported format')
    n, bits = int(top), int(precision)
    if n < 1 or not 1 <= bits <= 12000:
        raise ValueError('range')
    s = 2**bits
    data, values = [], []
    for i, line in enumerate(src):
        if i > n:
            raise ValueError('extra row')
        row = list(map(decode, line.split()))
        if len(row) != n+1:
            raise ValueError('bad row length')
        values.append([c[0] for c in row])
        data.append(row)
        for j, c in enumerate(row):
            if (not c[4] and c[3] > n.bit_length()) or not valid(values, s, i, j, c):
                raise ValueError(f'rejected ({i},{j})')
    if len(data) != n+1:
        raise ValueError('incomplete table')
    for i in range(1, n+1):
        for j in range(1, i+1):
            if values[i][j]+values[j][i] > s:
                raise ValueError(f'empty interval at ({i},{j})')
    return bits, data


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('book', type=Path)
    a = p.parse_args()
    with a.book.open(encoding='ascii') as file:
        bits, data = verify(file)
    n = len(data)-1
    pairs = sum(b == 0 and a > 0 for row in data for _, _, _, a, b in row)
    mixes = sum(0 < a < b for row in data for _, _, _, a, b in row)
    lifts = sum(b > 0 for row in data for _, _, _, a, b in row)
    print(f'checked {n*n} positive score pairs, {bits} bits, '
          f'{pairs} reflection claims, {lifts} affine claims including {mixes} interior weights')


if __name__ == '__main__':
    main()
