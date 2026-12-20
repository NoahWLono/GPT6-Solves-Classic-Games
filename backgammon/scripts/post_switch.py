"""Find strict policy changes after declining at 2-away, 1-away post-Crawford.

Separate exact home-board dynamic program. No contact files are needed
unless --packed is given to cross-check the selected witness.
"""
from argparse import ArgumentParser
from contextlib import closing
from fractions import Fraction
from verify import boards, endpoints, require, ROLLS


def sweep(n):
    sides = boards(n)
    moves = [None, *endpoints(sides)]
    height = [0]
    for group in moves[1:]:
        height.append(1+max(height[k] for roll in group for k in roll))
    unit = 36**(2*max(height)+2)
    m = len(sides)
    dmp = [[0]*m for _ in sides]
    leader = [[0]*m for _ in sides]
    for i in range(1,m):
        dmp[i][0] = -unit
    weights = [1+(d!=e) for d,e in ROLLS]
    pairs = [(i,j) for i in range(1,m) for j in range(1,m)]
    pairs.sort(key=lambda p: sum(map(height.__getitem__,p)))
    for i,j in pairs:
        outcomes = [-min(map(dmp[j].__getitem__, choices)) for choices in moves[i]]
        a = sum(w*z for w,z in zip(weights,outcomes))
        b = sum(w*max(0,z) for w,z in zip(weights,outcomes))
        require(a%36 == b%36 == 0,'precision')
        dmp[i][j] = a//36
        leader[i][j] = b//36
    count = switches = 0
    winner = None
    for i,j in pairs:
        for roll,w,choices in zip(ROLLS,weights,moves[i]):
            count += w
            if len(choices)==1:
                continue
            a = min(map(dmp[j].__getitem__,choices))
            b = min(map(leader[j].__getitem__,choices))
            after = min(leader[j][k] for k in choices if dmp[j][k]==a)-b
            if not after:
                continue
            before = min(dmp[j][k] for k in choices if leader[j][k]==b)-a
            require(before>0 and after>0, 'strict separation')
            switches += w
            record = (min(after,before),after,before,i,j,roll,choices)
            if winner is None or winner<record:
                winner = record
    print('slots',n,'positions',len(pairs),'ordered decisions',count,
          'disjoint optimal endpoint sets',switches)
    require(winner is not None,'no switch')
    _,a,b,i,j,roll,choices = winner
    def prob(x):
        return Fraction(unit-x,2*unit)
    print('largest smaller regret',sides[i],sides[j],roll)
    print('loss after declining',Fraction(a,2*unit),'decisive loss',Fraction(b,2*unit))
    print('successor, decisive win probability, match win probability after declining')
    price = {}
    for k in choices:
        price[sides[k]] = (prob(dmp[j][k]),prob(leader[j][k]))
        print(sides[k],*price[sides[k]])
    return sides[i],sides[j],roll,price


def compare(base, case):
    from late_match import PackedMatch, decode, probability
    from policy import trace_text
    x,y,dice,price = case
    with closing(PackedMatch(base)) as db:
        d = db.dmp_move(x,y,dice)
        late = db.trailer_rolled(x,y,dice)
        require(late[3], 'off-path checker certificate')
        for i,(idx,trace,v) in enumerate([d,late[:3]]):
            chosen = decode(idx%db.m,db.n) if idx>=3 else ()
            p = price[chosen][i]
            lo,hi = probability(v)
            require(p==max(z[i] for z in price.values()) and lo<=p<=hi, 'incompatible policy')
            print(('decisive','declined')[i], trace_text(trace),'exact optimum',p)


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--packed')
    args=ap.parse_args()
    witness=sweep(4)
    if args.packed:
        compare(args.packed,witness)
