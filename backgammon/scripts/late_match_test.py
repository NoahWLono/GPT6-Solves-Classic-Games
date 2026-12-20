"""Check a packed reader against exact rational two-man home recursion."""
from contextlib import closing
from fractions import Fraction as Q
from functools import lru_cache
import sys

from late_match import Match, PackedMatch, decode, S
from query import encode
from verify import boards, endpoints, ROLLS, require

sides=boards(2)
targets=[None,*endpoints(sides)]
weights=[1+(d!=e) for d,e in ROLLS]


def avg(f):
    return sum(w*f(i) for i,w in enumerate(weights))/36


@lru_cache(None)
def dmp(i,j):
    if not i:return Q(-1)
    return avg(lambda z:-min(dmp(j,k) if k else Q(-1) for k in targets[i][z]))


@lru_cache(None)
def leader(i,j):
    if not i or not j:return Q(0)
    return avg(lambda z:max(Q(0),-min(dmp(j,k) if k else Q(-1) for k in targets[i][z])))


def contains(pair,value):
    require(pair[0]<=value<=pair[1],(pair,value))


def check(db):
    for i in range(db.m):
        require(encode(decode(i,db.n),db.n)==i,'colex inverse')
    ids={db.index(a,b):(i,j) for i,a in enumerate(sides) if i
         for j,b in enumerate(sides) if j}
    require(len(ids)==729,'home coverage')
    choices=0
    for k,(i,j) in ids.items():
        a,b=sides[i],sides[j]
        s=dmp(i,j)
        contains(db.dmp(a,b),s)
        contains(db.state(a,b,'crawford','trailer')[0],(s-1)/2)
        contains(db.state(a,b,'crawford','leader')[0],(s+1)/2)
        before,choice,reply=db.state(a,b,'post','trailer')
        contains(before,min(0,s))
        require(choice=='double' and ((reply=='take' and s<=0) or (reply=='pass' and s>=0)),
                ('cube',a,b,s,choice,reply))
        contains(db.leader(a,b),leader(i,j))
        if isinstance(db,PackedMatch):
            contains(db.raw_leader(k),leader(i,j)*36*S)
        for z,dice in enumerate(ROLLS):
            t,_,v=db.dmp_move(a,b,dice)
            value=-dmp(*ids[t]) if t>=3 else Q(1)
            require(value==-min(dmp(j,u) if u else Q(-1) for u in targets[i][z]),
                    ('dmp',i,j,dice,t))
            contains(v,value)
            t,_,v,proved=db.trailer_rolled(a,b,dice)
            value=-leader(*ids[t]) if t>=3 else Q(0)
            require(proved and value==-min(leader(j,u) for u in targets[i][z]),
                    ('after decline',i,j,dice,t,proved))
            contains(v,value)
            choices+=weights[z]
    print('slots',db.n,'positions',len(ids),'ordered DMP and declined choices each',choices,
          'exact recursive values and optimal plays agree')


if __name__=='__main__':
    with closing(PackedMatch(sys.argv[1]) if len(sys.argv)==2 else Match()) as db:
        check(db)
