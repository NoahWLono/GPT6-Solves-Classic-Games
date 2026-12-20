"""Exact normalized unlimited money game, one original checker per side.

Freeze a trial pair of policies. Once a take is fixed, substitute twice the
row for rolling at opponent ownership. All hits still return to the bar cut.
"""
from fractions import Fraction as Q
import argparse
import json
import lzma
from pathlib import Path
from mini import Engine,states,M,idx,compress
from live_query import Live,UNIT


def solve(path):
    db=Live(1,path)
    engine=Engine(cap=1)
    values=[Q(sum(db.value(x*26+y,r)),2*UNIT) for r in range(4) for x,y in states]
    db.db.close()
    money=[Q(-1),Q(-2),Q(-3)]
    graph=[]
    for r in range(4):
        reverse=[1,0,2,3][r]
        for state in states:
            def dest(t):
                return (reverse*M+idx[t] if t[0] else 4*M+(0 if r==3 else -t[1]-1))
            graph.append([(w,tuple(map(dest,opts))) for w,opts in engine.graph[state]])
    for trial in range(10):
        v=values+money
        policy=[]
        for i,row in enumerate(graph):
            action=[(w,min(opts,key=v.__getitem__)) for w,opts in row]
            if i>=M:
                offer=2*v[i%M]
                base=-sum(w*v[j] for w,j in action)/36
                if min(1,offer)>base:
                    action=None if offer>=1 else [(2*w,j) for w,j in policy[i%M]]
            policy.append(action)
        values=engine.evaluate(range(4),policy,[Q(1)]*(4*M),money)
        v=values+money
        failed=0
        for i,row in enumerate(graph):
            roll=-sum(w*min(v[j] for j in opts) for w,opts in row)/36
            if i>=M:roll=max(roll,min(1,2*v[i%M]))
            failed+=roll!=v[i]
        print('trial',trial+1,'failed',failed,'maximum denominator bits',
              max(x.denominator.bit_length() for x in values))
        if not failed:
            return [compress(values[k*M:(k+1)*M]) for k in range(4)]
    raise ValueError('no verified fixed point')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('interval')
    p.add_argument('exact')
    args=p.parse_args()
    rows=solve(args.interval)
    out=Path(args.exact+'.tmp')
    with lzma.open(out,'wt',preset=3) as f:
        json.dump(rows,f,separators=(',',':'))
    out.replace(args.exact)
