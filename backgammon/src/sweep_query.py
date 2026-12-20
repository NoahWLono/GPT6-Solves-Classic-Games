"""Exact cubeless and unrestricted money decisions in separated single-win races."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import os
import struct
from subprocess import check_output
from verify import ROLLS
from rules import plays,side
from query import active,encode,parse

NAMES=['off','theirs','center','ours']
SWAP=(0,3,2,1)
BASE=36**3
WIRE=struct.Struct('<72H')
SCALE=BASE**18


def value(digits):
    if len(digits)!=72 or any(not 0<=x<BASE+(i<4) for i,x in enumerate(digits)):
        raise ValueError('digits')
    out=[0]*4
    for i,x in enumerate(digits):
        out[i%4]=BASE*out[i%4]+x
    if max(out)>SCALE:raise ArithmeticError('price above one')
    return tuple(Q(2*x,SCALE)-1 for x in out)


def upper(n,p):
    return comb(n+p,n)-1


def before(n,i):
    """Number of records in stages strictly before i."""
    records=0
    for p in range(1,13):
        lo=upper(n,p-1)+1
        hi=min(upper(n,p),i-1)
        if hi<lo:break
        records+=(hi-lo+1)*(2*upper(n,24-p)-lo-hi+1)
    return records


def raw(f,n,a,b):
    i=min(a,b)
    p=next(p for p in range(1,13) if upper(n,p)>=i)
    hi=upper(n,24-p)
    if not 1<=i<=max(a,b)<=hi:raise ValueError('race pair')
    k=before(n,i)+(b-a if a==i else hi-i+a-i)
    f.seek(k*WIRE.size)
    return value(WIRE.unpack(f.read(WIRE.size)))


def solve(x,y,n=None,dump=None):
    x,y=tuple(sorted(x)),tuple(sorted(y))
    if not x or not y or min(x+y)<1 or max(x)+max(y)>24:
        raise ValueError('two live sides in a separated race required')
    if n is None:n=max(len(x),len(y))
    if not max(len(x),len(y))<=n<=6:raise ValueError('at most six left per side')
    a,b=encode(x,n),encode(y,n)
    traces={}
    choices=set()
    for roll in ROLLS:
        moves={}
        for tr,(z,opp) in plays((side(*x),side(*y)),roll):
            if active(opp)!=y:raise ArithmeticError('contact')
            k=encode(active(z),n)
            moves.setdefault(k,[]).append(tr)
            choices.add(k)
        traces[roll]=moves
    if dump:
        if Path(dump).stat().st_size!=before(n,upper(n,12)+1)*WIRE.size:
            raise ValueError('dump length')
        with open(dump,'rb') as f:
            table={-1:raw(f,n,a,b)}
            for k in choices:table[k]=raw(f,n,b,k) if k else (Q(-1),)*4
    else:
        cmd=['build/race_sweep',str(n),'--query',str(a),str(b)]
        env=dict(os.environ)
        env.setdefault('OMP_NUM_THREADS','3')
        env.setdefault('OMP_WAIT_POLICY','PASSIVE')
        data=check_output(cmd,env=env,text=True)
        table={}
        for s in data.splitlines():
            k,*digits=map(int,s.split())
            if k in table:raise ValueError('duplicate key')
            table[k]=value(digits)
        if table.keys()!=choices|{-1}:raise ValueError('endpoint disagreement')
        if 0 in table and table[0]!=(Q(-1),)*4:raise ValueError('terminal value')
    root=table[-1]
    chart={}
    for r in range(4):
        for dice in ROLLS:
            prices={k:-table[k][SWAP[r]] for k in traces[dice]}
            best=max(prices.values())
            chart[r,dice]=(best,[t for k,v in prices.items() if v==best for t in traces[dice][k]])
    rolled=tuple(sum((1+(d!=e))*chart[r,(d,e)][0] for d,e in ROLLS)/36 for r in range(4))
    take=2*rolled[1]
    offer=min(Q(1),take)
    actual=rolled[:2]+tuple(max(p,offer) for p in rolled[2:])
    if actual!=root:raise ArithmeticError(('Bellman residual',actual,root))
    return root,rolled,chart


def trace(t):
    return ' '.join(f'{z.source}/{z.target}({z.die})' for z in t)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('x',help='roller distances, comma-separated')
    p.add_argument('y',help='opponent distances, comma-separated')
    p.add_argument('--n',type=int)
    p.add_argument('--dump')
    p.add_argument('--dice',nargs=2,type=int,choices=range(1,7))
    p.add_argument('--cube',choices=NAMES,default='center')
    p.add_argument('--all',action='store_true',help='show all tied traces, including reordered steps')
    a=p.parse_args()
    root,rolled,chart=solve(parse(a.x),parse(a.y),a.n,a.dump)
    r=NAMES.index(a.cube)
    print('right',a.cube,'equity',root[r],'roll equity',rolled[r])
    def show(f,dice):
        v,ts=chart[f,dice]
        print('dice',*dice,'equity',v,'optimal traces',len(ts))
        for t in ts if a.all else ts[:1]:print(' ',trace(t))
    if r>=2:
        take=2*root[1]
        offer=min(Q(1),take)
        act='double' if rolled[r]<offer else 'roll' if rolled[r]>offer else 'roll or double'
        reply='take' if take<1 else 'pass' if take>1 else 'take or pass'
        print('offer',offer,'optimal',act,'response',reply,'take equity',take)
    throws=[tuple(sorted(a.dice))] if a.dice else ROLLS
    print('conditional on rolling without an offer')
    for dice in throws:show(r,dice)
    if r>=2:
        print('conditional on an accepted double, in units of the new stake')
        for dice in throws:show(1,dice)


if __name__=='__main__':main()
