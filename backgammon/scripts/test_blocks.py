"""Independent active-set and integer checks for the C++ pass eliminator."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from random import Random
from subprocess import run


def require(b):
    if not b:
        raise ArithmeticError("block mismatch")


def cases():
    rng = Random(361261)
    for faces in (2, 6):
        d = faces**2
        for i, j in product(range(faces+1), repeat=2):
            k, l = i*i, j*j
            if min(k, l) == d:
                continue
            for unit in (1, 17, 2**28, 2**56):
                for r in range(20):
                    def draw(n):
                        if r <= 6:
                            return (d-n)*unit*(r-3)
                        if r <= 10:
                            return (d-n)*unit*rng.choice((3, -3))
                        if r <= 14:
                            return rng.randrange(-1, 2) if n < d else 0
                        return rng.randrange(-3*unit*(d-n), 3*unit*(d-n)+1)
                    yield (d, unit, k, l, *(draw(n) for n in [k]*4+[l]*4))


def inspect(record, reply):
    d, unit, k, l, *v = record
    a, b = v[:4], v[4:]
    data = reply.split()
    require(len(data) == 17)
    u, x, c, j, w, y, e, r = map(Q, data[:8])
    ua, ub = tuple(map(int,data[8:12])), tuple(map(int,data[12:16]))
    def check(z, n, values, other, rounding=None):
        def roll(i):
            res = Q(z[i]-n*other[1-i if i<2 else i],d)
            return res if rounding is None else rounding(res)
        require(values[0] == roll(0))
        for i in range(1,4):
            require(values[i] == max(roll(i), min(unit, 2*values[0])))
    lhs, rhs = (u,x,c,j), (w,y,e,r)
    check(a, k, lhs, rhs)
    check(b, l, rhs, lhs)
    check(a, k, ua, ub, ceil)
    check(b, l, ub, ua, floor)
    for i in range(4):
        require(ua[i] >= lhs[i] and ub[i] <= rhs[i])
    # Enumerate all possible active equations of the two owned prices.
    # At a best point neither can be off its active affine branch.
    # On an entire interval of fixed points, a boundary makes a constant
    # branch active by continuity. Thus its extreme is also tested.
    zn = d*d-k*l
    c0 = Q(d*a[1]-k*b[0], zn)
    c1 = Q(d*b[1]-l*a[0], zn)
    def first(z):
        return max(c0, min(unit, 2*Q(a[0]-k*z,d)))
    def second(z):
        return max(c1, min(unit, 2*Q(b[0]-l*z,d)))
    xs = {Q(unit), c0, first(unit), first(c1)}
    if 4*k*l != d*d:
        xs.add(Q(2*d*a[0]-4*k*b[0],d*d-4*k*l))
    roots = [t for t in xs if first(second(t))==t]
    require(x == max(roots) and y == second(x))
    return int(data[-1]), len(roots)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('program', nargs='?', default='build/block_probe')
    args = parser.parse_args()
    records = list(cases())
    text = ''.join(' '.join(map(str,q))+'\n' for q in records)
    response = run([args.program],input=text,capture_output=True,text=True,check=True)
    lines = response.stdout.splitlines()
    require(len(lines)==len(records))
    results = []
    for r, line in zip(records,lines):
        try:
            results.append(inspect(r,line))
        except Exception:
            print("failed", r, line)
            raise
    bad = ('36 1 36 36', '4 1 1 -1', '4 1 1 5', '37 1 0 0', '4 0 0 0',
           f'4 {2**56+1} 0 0', '4 1 0 0 13', '4 1 0 0 -13')
    for r in bad:
        p = run([args.program],input=r+' 0'*8+'\n',text=True,capture_output=True)
        require(p.returncode == 1 and not p.stdout)
    print('blocks',len(results),'exact_fields',8*len(results),'directed_fields',8*len(results),
          'multiroot',sum(y>1 for _,y in results),'max_corrections',max(x for x,_ in results),
          'rejections',len(bad))
