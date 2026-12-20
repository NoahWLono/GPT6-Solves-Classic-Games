"""Extract n-turn unconditional security decisions from the (n-1)-turn file.

Regenerate the previous horizon with build/cutoff. Use the new remaining
horizon after each checker turn. At zero, never offer and pass every offer.
"""
import argparse
from fractions import Fraction as Q
from live_query import Live, UNIT, RIGHTS
from query import parse
from verify import ROLLS


def bounds(db,x,y,r):
    lo,hi=0,0
    for d,e in ROLLS:
        (a,_,_),b=db.choices(x,y,r,(d,e))
        lo+=(1+(d!=e))*a
        hi+=(1+(d!=e))*b
    return lo//36,-((-hi)//36)


def decision(db,x,y,r):
    lo,hi=bounds(db,x,y,r)
    if r==0:return (lo,hi),'roll',None
    a,b=bounds(db,x,y,0)
    send=min(UNIT,2*a)
    return ((max(lo,send),max(hi,min(UNIT,2*b))),
            'double' if send>lo else 'roll','take' if 2*b<=UNIT else 'pass')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int,choices=(1,2,3))
    p.add_argument('previous',help='raw n-1 horizon from build/cutoff out=...')
    p.add_argument('x')
    p.add_argument('y')
    p.add_argument('--cube',choices=RIGHTS,default='center')
    p.add_argument('--dice',type=int,nargs=2)
    args=p.parse_args()
    db=Live(args.n,args.previous)
    try:
        x,y=parse(args.x),parse(args.y)
        r=RIGHTS.index(args.cube)
        interval,act,reply=decision(db,x,y,r)
        print('current stakes',*(Q(z,UNIT) for z in interval))
        print('choose',act,'reply to a legal offer',reply)
        if args.dice:
            (l,_,tr),h=db.choices(x,y,r,tuple(args.dice))
            print('at preexisting cube',tr or 'dance',Q(l,UNIT),Q(h,UNIT))
    finally:
        db.db.close()
