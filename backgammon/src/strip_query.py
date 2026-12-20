"""One original checker each. Finite score bounds and eventual policies.

The policy command is deliberately separate from finite-score evaluation.
Its conclusions hold for fixed m and sufficiently large n. Run
make check-strips and make check-fourth to validate the certificate files.
"""
import argparse
import csv
from pathlib import Path
from check_mini import check, positions, dice
from check_post_rate import Independent
from check_strip_profiles import Band
from post_query import Query, DecimalBound, decimal


def cap(x):
    m, e = x
    if m and len(str(m)) + e >= 1:
        return (1, 0)
    return x


def largest(a, b):
    if min(a[0], b[0]) == 0:
        return max(a, b)
    la,lb = len(str(a[0]))+a[1],len(str(b[0]))+b[1]
    if la != lb: return a if la > lb else b
    e = min(a[1],b[1])
    return max(a[0]*10**(a[1]-e),b[0]*10**(b[1]-e)),e


def scale(calc, x, num, den):
    r = calc.prec+2+len(str(den))
    return calc.normalize(calc.div(x[0]*num*10**r, den),x[1]-r)


def complement(x, digits, upper):
    # At most digits digits after the unit point. Round away from
    # the true answer even if x is too small to affect the display.
    m,e = x
    calc = DecimalBound(digits, not upper)
    shift = e+digits
    if shift >= 0: z = m*10**shift
    elif -shift > len(str(m)): z = int(m != 0 and not upper)
    else: z = calc.div(m,10**(-shift))
    return 10**digits-z, -digits


def bounds(root, n, m, digits, elementary=False):
    check(n >= 1 and m >= 1 and 1 <= digits <= 300, 'positive scores and 1..300 digits')
    if n < m:
        hi,lo = bounds(root,m,n,min(300,digits+1),elementary)
        return [complement(lo,digits,False),complement(hi,digits,True)]
    if n == m: return [(5,-1),(5,-1)]
    if not elementary and m in (3,4):
        # The published normalized indices guarantee at most 40
        # displayed significant digits, even if the user asks for more.
        from third_query import Index
        return Index(root,m).bounds(n,{'opening':None},min(40,digits))['opening']
    base = Query(root,n,c=int(m>1))
    _,weights = next(base.lookup())
    prec = digits+2*len(str(n))+12
    p0,p1 = base.bounds(weights,min(prec,600))
    lo,hi = DecimalBound(prec,False),DecimalBound(prec,True)
    if m > 2:
        q = (m-1)//2
        low = term = scale(lo,p0,31,50)
        k = n//6
        for i in range(1,min(k,q)+1):
            term = scale(lo,term,k+1-i,108*i)
            low = lo.inner([low,term],[(1,0),(1,0)])
        p0 = largest(low,p0)
        for i in range(1,q+1):
            p1 = cap(scale(hi,p1,n+i,i))
            if p1 == (1,0): break
    return [DecimalBound(digits,False).normalize(*p0),cap(DecimalBound(digits,True).normalize(*p1))]


def reply(path, m, cube, board):
    if board[0] <= 3: return 'pass'
    if cube != 1 or m % 2: return 'take'
    with path.open(newline='') as f:
        for row in csv.DictReader(f):
            if (int(row['leader_on_roll']),int(row['trailer'])) == board:
                return 'take' if (m-2)//2 >= int(row['first_take_k']) else 'pass'
    raise ValueError('missing response')


def future(root, m, cube, owner, player, board, roll):
    check(m >= 2, 'm>=2 required, use post_query for one-away play')
    check(cube >= 1 and not cube & (cube-1) and (owner == 'center') == (cube == 1),
          'use center at 1 and an owner at a power of two')
    check(board in positions and (roll is None or roll in dice), 'board or dice')
    c = 2 if owner == 'leader' else 1
    rate = Independent(root/'post1.rate.xz')
    table = Band(root/'profiles', min(64,cube//c),rate)
    yield 'eventual policy as n tends to infinity with m fixed at '+str(m)
    q = (m-1)//2
    yield 'leading multiple of P(n) is '+('C' if m%2 else f'(1 + {q} B C)')+f' (A n)^{q}/{q}!'
    if player == 0:
        yield 'trailer '+table.row(c,player,board)
    elif owner != 'trailer' and m > cube:
        yield 'leader roll, trailer would '+reply(root/'strip.csv',m,cube,board)+' if offered'
    else:
        yield 'leader roll, no offer legal'
    if roll is not None:
        yield 'if rolling (opponent,mover) '+str(table.move(c,player,board,roll)[1])
        if player == 0 and c == 1:
            yield 'after take (opponent,mover) '+str(table.move(2,player,board,roll)[1])
        if player == 1 and owner != 'trailer' and m > cube:
            higher = Band(root/'profiles',min(64,cube*2),rate)
            yield 'after take (opponent,mover) '+str(higher.move(1,player,board,roll)[1])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',default=Path('certs'),type=Path)
    mode = ap.add_subparsers(dest='mode',required=True)
    finite = mode.add_parser('bounds')
    finite.add_argument('away',nargs=2,type=int)
    finite.add_argument('--digits',type=int,default=16)
    finite.add_argument('--elementary',action='store_true',
                        help='show the binomial bounds even for scores 3 and 4')
    policy = mode.add_parser('eventual')
    policy.add_argument('m',type=int)
    policy.add_argument('board',nargs=2,type=int)
    policy.add_argument('--cube',type=int,default=1)
    policy.add_argument('--owner',choices=('center','trailer','leader'),default='center')
    policy.add_argument('--leader-rolls',action='store_true')
    policy.add_argument('--dice',nargs=2,type=int)
    args = ap.parse_args()
    if args.mode == 'bounds':
        interval = bounds(args.root,*args.away,args.digits,args.elementary)
        print('first side match probability, score',*args.away,'away')
        print('['+', '.join(map(decimal,interval))+']')
    else:
        for row in future(args.root,args.m,args.cube,args.owner,int(args.leader_rolls),
                          tuple(args.board),tuple(args.dice) if args.dice else None):
            print(row)


if __name__ == '__main__':
    main()
