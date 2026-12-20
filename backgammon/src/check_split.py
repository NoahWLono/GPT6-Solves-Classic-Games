"""Verify finite two-copy comparisons using integer upper bounds on powers.

The input contains no assumed policies or engine probabilities. Each line
gives A B W, followed by one or more groups a b u v. The first level
matches at center. Each interior level uses both owned-cube comparisons.
The final level can pass for a fraction of the second coefficient.
"""
from argparse import ArgumentParser
from pathlib import Path

DEFAULT = Path(__file__).resolve().parents[1] / 'certs' / 'split.txt'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def ceil(x, y):
    return (x+y-1)//y


def verify(A, B, W, groups):
    need(A>0 and B>0 and W>0 and len(groups)>=2, 'header or depth')
    need((A+1)**6 <= 2*A**6, 'Crawford')
    price, loss = ceil(W*(A+1), A), ceil(W*B, B+1)
    x, y, z = W, W, 2*W
    for i, (a, b, u, v) in enumerate(groups):
        need(min(a,b,u,v)>=0 and a<=y and b<=x, 'weights')
        # Homogenize over W**6, independently of how the proposal was found.
        den = W**6
        P = [price**j*W**(6-j) for j in range(7)]
        L = [loss**j*W**(6-j) for j in range(7)]
        for f in (1, 2, 3):
            need(x*P[f]+y*L[f] <= z*den and x*L[f]+y*P[f] <= z*den,
                 'same-stake terminal')
            if not i:
                need(b==x and u==0 and v*W+(y-a)*price<=z*W, 'center')
            elif i+1==len(groups):
                need(b==0 and v==0 and u*W+(y-a)*price<=z*W, 'final pass')
                need(x*P[f]+a*L[2*f] <= u*den and x*L[f]+a*P[2*f] <= u*den,
                     'unmatched terminal')
            else:
                need(x*P[f] <= z*den and y*P[2*f] <= z*den, 'sufficient stake')
                need(u+v<=z, 'split')
                need((x-b)*P[f]+(y-a)*L[2*f]<=u*den and
                     (x-b)*L[f]+(y-a)*P[2*f]<=u*den, 'split terminal')
        x, y, z = a, b, v
        price, loss = ceil(price**2,W), ceil(loss**2,W)


def read(filename=DEFAULT):
    rows = {}
    for line in Path(filename).read_text(encoding='ascii').splitlines():
        fields=line.split()
        need(len(fields)>=11 and len(fields)%4==3, 'row format')
        need(all(f.isdecimal() for f in fields), 'unsigned integer')
        A, B, W, *xs=map(int,fields)
        groups=list(zip(xs[::4],xs[1::4],xs[2::4],xs[3::4]))
        need((A,B) not in rows,'duplicate')
        verify(A,B,W,groups)
        rows[A,B]=W,groups
    need(rows,'empty file')
    return rows


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('path', nargs='?', type=Path, default=DEFAULT)
    rows=read(p.parse_args().path)
    print('verified', len(rows), 'integer plans,', sum(len(i) for _,i in rows.values()),
          'levels, maximum depth', max(len(i) for _,i in rows.values()))


if __name__=='__main__':
    main()
