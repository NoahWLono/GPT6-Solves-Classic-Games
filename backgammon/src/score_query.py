"""Query a previously verified score archive. Scores are points *away*.

For an opening, the first player is the first named player. With --dice,
the trace shows how that player should play if they win the toss. Otherwise
the first player is the roller, and each side lists its own distances to off.
"""
import argparse
from contextlib import closing
from fractions import Fraction
from math import comb
import mmap
from pathlib import Path
import struct

from query import active,encode,parse
from rules import plays,side,consistent,multiplier
from verify import ROLLS

S=2**56


def neg(v):
    return -v[1],-v[0]


def average(rows):
    l=sum(w*x[0] for w,x in rows)
    h=sum(w*x[1] for w,x in rows)
    return l,h


class Scores:
    def __init__(self,folder):
        self.folder=Path(folder)
        plan=(self.folder/'plan').read_text().splitlines()
        magic,n,mode,cap,c,f=plan[0].split()
        if magic!='DSCH1' or len(plan)!=1+int(c)+int(f):raise ValueError('plan')
        self.n=int(n)
        self.cap=int(cap)
        self.mode=mode
        self.m=comb(25+self.n,self.n)
        self.rate=1 if mode=='match' else 2
        self.ids={}
        self.laws={}
        self.openings={}
        self.buffers={}
        for line in plan[1:1+int(c)]:
            *k,t=map(int,line.split())
            self.ids[tuple(k)]=t
        for line in plan[1+int(c):]:
            t,other,*terms,take=map(int,line.split())
            self.laws[t]=(other,terms,take)
        self.start=tuple(range(25-self.n,25))

    def close(self):
        for raw in self.buffers.values():raw.close()
        self.buffers.clear()

    def base(self,t,k):
        if k<3:
            opponent=self.laws[t][0]
            return neg(self.award(self.laws[opponent][1][k]))
        if t not in self.buffers:
            with (self.folder/f'v{t}').open('rb') as f:
                src=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
                if len(src)!=16*self.m**2:
                    src.close()
                    raise ValueError('wrong table size')
                self.buffers[t]=src
        return struct.unpack_from('<qq',self.buffers[t],16*k)

    def award(self,term):
        return self.fresh(term) if term>0 else (-term*S,)*2

    def index(self,a,b):
        board=(side(*a,n=self.n),side(*b,n=self.n))
        if not a or not b or not consistent(board,self.n):raise ValueError('bad board')
        return encode(a,self.n)*self.m+encode(b,self.n)

    def options(self,t,a,b,dice):
        self.index(a,b)
        other=self.laws[t][0]
        board=side(*a,n=self.n),side(*b,n=self.n)
        result={}
        for trace,(x,y) in plays(board,dice):
            k=multiplier(y)-1 if x[0]==self.n else self.index(active(y),active(x))
            result.setdefault(k,(neg(self.base(other,k)),trace))
        return result

    def choice(self,t,a,b,dice):
        opt=self.options(t,a,b,dice)
        chosen=max(opt,key=lambda k:(opt[k][0][0],-k))
        return chosen,opt[chosen][1],tuple(max(x[j] for x,_ in opt.values()) for j in range(2))

    def opening_sum(self,t):
        return average([(1,self.choice(t,self.start,self.start,r)[2]) for r in ROLLS if r[0]!=r[1]])

    def fresh(self,t):
        other=self.laws[t][0]
        if other==t:return 0,0
        if t not in self.openings:
            x,y=self.opening_sum(t),self.opening_sum(other)
            self.openings[t]=(x[0]-y[1])//30,-((y[0]-x[1])//30)
            self.openings[other]=neg(self.openings[t])
        return self.openings[t]

    def price(self,t,k):
        _,win,accepted=self.laws[t]
        if not accepted:return None
        yes=tuple(self.rate*z for z in self.base(accepted,k))
        no=self.award(win[0])
        which='take' if yes[::-1]<=no[::-1] else 'pass'
        return which,yes,no,tuple(map(min,yes,no))

    def decision(self,t,a,b):
        k=self.index(a,b)
        v=self.base(t,k)
        r=average([(1 if d==e else 2,self.choice(t,a,b,(d,e))[2]) for d,e in ROLLS])
        price=self.price(t,k)
        give=False
        if price:
            low,high=(36*z for z in price[3])
            give=((self.rate==1 and high>r[0] and low>=36*v[0]) or (low,high)>r)
        return 'double' if give else 'roll',v,r,price

    def label(self,interval,divisor=1):
        v=tuple(Fraction(x,S*divisor) for x in interval)
        if self.mode=='match':v=tuple((x+1)/2 for x in v)
        return '['+', '.join(str(x) for x in v)+'] (about '+format(float(sum(v)/2),'.12g')+')'


def display_choice(table,t,a,b,dice,where):
    k,tr,v=table.choice(t,a,b,dice)
    steps=' '.join(f'{x.source}/{x.target}' for x in tr) or 'dance'
    print(where,steps,'child',k,table.label(v))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory')
    ap.add_argument('roller',nargs='?',type=parse)
    ap.add_argument('opponent',nargs='?',type=parse)
    ap.add_argument('--away',nargs=2,type=int)
    ap.add_argument('--post',action='store_true')
    ap.add_argument('--jacoby',action='store_true')
    ap.add_argument('--cube',type=int,default=1)
    ap.add_argument('--owner',choices=['self','opponent','center'],default='center')
    ap.add_argument('--opening',action='store_true')
    ap.add_argument('--dice',type=int,nargs=2,choices=range(1,7))
    a=ap.parse_args()
    with closing(Scores(a.directory)) as table:
        if table.mode=='match':
            if a.jacoby or not a.away:ap.error('supply --away for matches')
            u=a.post
            print('Match-winning probability')
        else:
            if a.away or a.post:ap.error('score is only for matches')
            u=a.jacoby
            print('Expected points per current stake')
        k=(*(a.away or (0,0)),int(u),a.cube,{'self':1,'opponent':-1,'center':0}[a.owner])
        if k not in table.ids:ap.error('score or cube right outside plan')
        t=table.ids[k]
        print('context',k,'table',t)
        if a.opening:
            if a.roller or a.opponent or table.mode=='late' or a.cube!=1:ap.error('invalid opening')
            print('before opening throw',table.label(table.fresh(t)))
            print('conditional on winning toss',table.label(table.opening_sum(t),15))
            if a.dice:
                if a.dice[0]==a.dice[1]:ap.error('ties reroll')
                display_choice(table,t,table.start,table.start,tuple(a.dice),'opening')
            return
        if not a.roller or not a.opponent:ap.error('provide two sides or --opening')
        x,y=a.roller,a.opponent
        action,v,r,offer=table.decision(t,x,y)
        print(action,table.label(v))
        print('if rolling',table.label(r,36))
        if offer:
            choice,yes,no,value=offer
            print('reply',choice,'if taken',table.label(yes),'if passed',table.label(no))
        if a.dice:
            display_choice(table,t,x,y,tuple(a.dice),'rolled without offer')
            if offer:display_choice(table,table.laws[t][2],x,y,tuple(a.dice),'after acceptance')


if __name__=='__main__':main()
