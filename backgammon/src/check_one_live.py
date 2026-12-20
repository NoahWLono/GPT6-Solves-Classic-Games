"""Independent all-dice check of the exact unlimited one-original-man solution.

In addition to signed Bellman equality, this computes and rechecks an
absolute-stake barrier against an arbitrary opposing policy. The barrier
makes the exact chosen policies safe even against unlimited deviations.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import json
import lzma
from check_mini import dest,positions,dice,check

rights=['theirs','ours','center','jacoby']


class One:
    def __init__(self,path):
        with lzma.open(path,'rt') as f: rows=json.load(f)
        check(len(rows)==4,'expected four fields')
        self.val=[]
        for a in rows:
            d=int(a[0],16)
            check(d>0 and len(a)==602,'matrix size or denominator')
            self.val.append(dict(zip(positions,(Q(int(x,16),d) for x in a[1:]),strict=True)))

    def after(self,t,r):
        if not t[1]:
            return Q(1 if r==3 else 3 if t[0]>=19 else 2)
        return -self.val[(1,0,2,3)[r]][t]

    @lru_cache(None)
    def action(self,s,r,d):
        return min(dest(*s,*d),key=lambda t:(-self.after(t,r),t))

    def policy(self,s,r):
        base=sum(self.after(self.action(s,r,d),r) for d in dice)/36
        if r==0:
            return base,False,False
        take=2*self.val[0][s]
        offer=min(1,take)
        return max(base,offer),offer>base,take<=1

    def verify(self):
        policies={}
        for s in positions:
            for r in range(4):
                value,offer,take=self.policy(s,r)
                check(value==self.val[r][s] and -3<=value<=3,(s,r,'Bellman'))
                if r==1:policies[s]=(offer,take)
        print('checked exact values',len(positions)*4,'ordered roll decisions',len(positions)*4*36)
        return policies

    def moment(self,policy):
        # Use unscaled integer upper bounds for final stake.
        # Row index 2*r + f where f is whether the on-roll player follows us.
        # The two columns for opponent ownership are pure roll nodes.
        scale=1
        graph={}
        for s in positions:
            for r in (0,1):
                graph[s,r]=[(self.action(s,r,d),dest(*s,*d)) for d in dice]
        def candidate(H,s):
            total=[]
            for r in (0,1):
                def query(t,f):
                    return H[t][2*(1-r)+f] if t[1] else scale
                total.append(sum(max(query(t,1) for t in opts) for _,opts in graph[s,r]))
                total.append(sum(query(t,0) for t,_ in graph[s,r]))
            offer,take=policy[s]
            total[2]=max(total[2],2*total[0] if take else 36*scale)
            if offer:total[3]=max(36*scale,2*total[1])
            return total
        H=dict.fromkeys(positions,(scale,)*4)
        for n in range(200):
            new={s:tuple(max(scale,(x+35)//36) for x in candidate(H,s)) for s in positions}
            if new==H:break
            H=new
        for s in positions:
            check(all(h>=scale and 36*h>=v for h,v in zip(H[s],candidate(H,s),strict=True)),
                  (s,'insufficient stake bound'))
        print('unilateral stake bound',max(map(max,H.values())),'in owned states, step',n+1)
        return H


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('path')
    p.add_argument('--position',type=int,nargs=2)
    p.add_argument('--cube',choices=rights,default='center')
    p.add_argument('--dice',type=int,nargs=2)
    args=p.parse_args()
    db=One(args.path)
    pol=db.verify()
    db.moment(pol)
    if args.position:
        s=tuple(args.position)
        check(s in positions,'invalid position')
        r=rights.index(args.cube)
        x,offer,take=db.policy(s,r)
        print('equity',x,'choose','double' if offer else 'roll','response',
              ('take' if take else 'pass') if r else None)
        if args.dice:
            d,e=args.dice
            check((d,e) in dice,'invalid roll')
            t=db.action(s,r,(d,e))
            print('chosen endpoint (opponent, self)',t,'equity when rolling',db.after(t,r))
