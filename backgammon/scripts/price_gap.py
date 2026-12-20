"""Recompute the comparison witness in an audited full home position."""
from argparse import ArgumentParser
from pathlib import Path
from verify import boards,ROLLS
from precise_query import solve,trace
from query import active
from rules import side,plays

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('limit',type=int,nargs='?',default=15)
    parser.add_argument('--describe',action='store_true')
    args=parser.parse_args()
    n=args.limit
    data=Path(f'benchmarks/check-precise{n}.txt').read_text()
    t,=[dict((s,int(v)) for s,v in (part.split('=') for part in line.split()))
        for line in data.splitlines() if line.startswith('minimum_projection=')]
    rows=boards(n)
    x,y=rows[t['mover']],rows[t['other']]
    dice=ROLLS[t['roll']]
    print('mover',x,'opponent',y,'roll',dice,flush=True)
    for k in ('best','competitor'):print(k,rows[t[k]],flush=True)
    if args.describe:return
    pre,chart=solve(x,y,n=n)
    choices=chart[dice]
    endpoints={tr:active(a) for tr,(a,b) in plays((side(*x),side(*y)),dice)}
    prices=[]
    for k in ('best','competitor'):
        v,tr=next((v,a) for v,a in choices if endpoints[a]==rows[t[k]])
        print(k,trace(tr),v)
        prices.append(2-v)
    d=prices[1]-prices[0]
    scale=36**11
    if (prices[0]!=2-choices[0][0] or not d>0 or
        int(prices[1]*scale)-int(prices[0]*scale)!=t['minimum_projection']):
        raise ArithmeticError('witness mismatch')
    print('pre-roll',pre)
    print('gap',d,'about',float(d))
    print('projection',t['minimum_projection'])

if __name__=='__main__':main()
