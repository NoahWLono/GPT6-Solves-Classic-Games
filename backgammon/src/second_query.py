"""Read the n-away versus two-away certificate. All prices favor the n-away side."""
import argparse
from pathlib import Path

from check_second import PositionSet,inputs,prices,check,Q,positions
from post_query import decimal,Query,dice


def one(r,tier,p,s,roll):
    g=r.high if tier in ('two-T','four-L') else r.base
    c=1 if tier in ('center','two-T') else 2
    n=r.n
    check(n>2 or tier!='four-L','four cube unavailable at two-away both')
    def prob(x,k=1):return Q(x,k*g.d*r.D)
    if s is None:
        check(tier=='center' and p==0,'opening order and cube are determined')
        yield 'opening',prob(g.opening(1),30)
        if roll is None:return
        check(roll[0]!=roll[1],'reroll ties at opening')
        p=int(roll[0]<roll[1])
        s=(24,24)
    else:
        action=g.decision(c,p,s)
        if tier=='center' and p:
            action='roll/'+r.leader(s)
        yield 'pre-roll '+action,prob(g.db[c,p,s])
        if tier=='center' and p:
            yield 'after take',Q(r.high.db[1,1,s],r.high.d*r.D)
            yield 'after pass',prob(r.craw,30)
            yield 'roll',prob(g.db[1,1,s])
        elif c==1 and g.allow and not p:
            yield 'after take',prob(g.db[2,0,s])
            yield 'after pass',prob(g.unit[1])
            yield 'roll',prob(sum(g.move(c,0,s,z)[0] for z in dice),36)
    if roll:
        z,xy=g.move(c,p,s,roll)
        yield ('two-away' if p else 'trailer')+' chooses (opponent,mover) '+str(xy),prob(z)


class Reader(Query):
    def __init__(self,root,n,tier,p,s,roll):
        check(n>=2,'use post_query for one away')
        tables=inputs(root/'second')
        last=len(tables)+1
        first,P,self.h=prices(root,min(n,last))
        self.n=n
        self.k=max(0,n-last)
        self.rows=[]
        scores=[n] if n<=last else range(last,last-6,-1)
        for i in scores:
            board=PositionSet(root,tables,i,first,P)
            self.rows.append(list(one(board,tier,p,s,roll)))

    def results(self,digits,exact):
        for columns in zip(*self.rows,strict=True):
            labels,self.stack=zip(*columns)
            check(len(set(labels))==1,'policy inconsistency in tail')
            w=list(self.stack) if self.k==0 else [Q(1)]+[Q(0)]*5
            yield labels[0],self.bounds(w,digits),self.exact(w) if exact else None


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('away',type=int)
    ap.add_argument('--root',type=Path,default=Path('certs'))
    ap.add_argument('--tier',choices=['center','two-L','two-T','four-L'],default='center')
    ap.add_argument('--leader-rolls',action='store_true')
    ap.add_argument('--board',type=int,nargs=2,metavar=('MOVER','OPPONENT'))
    ap.add_argument('--dice',type=int,nargs=2,metavar=('D','E'))
    ap.add_argument('--digits',type=int,default=24)
    ap.add_argument('--exact',action='store_true',help='fractions in hexadecimal, for modest scores')
    a=ap.parse_args()
    check(2<=a.digits<=500,'precision out of range')
    check(not a.board or tuple(a.board) in positions,'invalid board')
    check(not a.dice or tuple(a.dice) in dice,'invalid dice')
    r=Reader(a.root,a.away,a.tier,int(a.leader_rolls),a.board and tuple(a.board),
             a.dice and tuple(a.dice))
    print('trailer match-winning probability',a.away,'away vs 2,',a.tier)
    for label,(lo,hi),v in r.results(a.digits,a.exact):
        print(label,'['+decimal(lo)+', '+decimal(hi)+']')
        if v is not None:print('rational',hex(v.numerator)+'/'+hex(v.denominator))


if __name__=='__main__':main()
