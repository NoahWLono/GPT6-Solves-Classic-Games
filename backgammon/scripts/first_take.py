"""Check sufficient conditions for equality of two Hypergammon openings.
First run the complete match barrier verifier on this same directory."""
from argparse import ArgumentParser
from contextlib import closing
from fractions import Fraction
from itertools import combinations_with_replacement
from score_query import Scores, S
from query import encode
from verify import ROLLS, require


def check(table):
    require(table.n==3 and table.mode=='match' and table.cap>=3,'chart')
    trailer=table.ids[2,1,0,1,0]
    leader=table.ids[1,2,0,1,0]
    post=table.ids[3,1,1,1,0]
    other=table.ids[1,3,1,1,0]
    p=table.ids[2,1,1,1,0]
    require(table.laws[trailer]==(leader,[0,-1,-1],0) and
            table.laws[leader]==(trailer,[-1,-1,-1],0) and
            table.laws[post]==(other,[p,0,-1],trailer) and
            table.laws[other]==(post,[-1,-1,-1],0),'labels')
    cap=table.fresh(p)
    require(cap[1]<0,'single upper bound')
    sides={encode(s,3):tuple(d for d in s if d)
           for s in combinations_with_replacement(range(26),3)}
    require(len(sides)==table.m,'index')
    def board(k):
        a,b=divmod(k,table.m)
        require(a>0 and b>0,'early finish')
        return sides[a],sides[b]
    start=table.start
    entries=[]
    def reply(a,b,r):
        options=table.options(leader,a,b,r)
        require(all(k>=3 for k in options),'unexpected terminal')
        # Leader chooses the smallest trailer price. The table lists
        # the negative of that price. A single valid upper bound suffices.
        upper=min(-v[0] for v,_ in options.values())
        require(upper<cap[0],(a,b,r,upper,cap))
        entries.append((upper,a,b,r))
    seen=set()
    for d,e in ROLLS:
        if d==e:continue
        reply(start,start,(d,e))
        for k in table.options(trailer,start,start,(d,e)):
            seen.add(k)
    require(len(entries)==15 and len(seen)==86,'opening count')
    for k in sorted(seen):
        for r in ROLLS:
            reply(*board(k),r)
    peak,a,b,r=max(entries)
    v=table.fresh(trailer)
    print('trailer first moves',len(seen),'leader choices by roll and board',len(entries))
    print('pass probability',table.label(cap))
    print('largest upper bound on a least accepted trailer price',Fraction(S+peak,2*S))
    print('where leader',a,'trailer',b,'dice',r)
    print('minimum clearance in probability',Fraction(cap[0]-peak,2*S))
    print('common opening',table.label(v))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('directory')
    args=p.parse_args()
    with closing(Scores(args.directory)) as table:
        check(table)
