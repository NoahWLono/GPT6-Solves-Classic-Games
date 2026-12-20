"""Exact single-win races on all 24 points, up to three or four left per side."""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys
from verify import require, ROLLS

FLAG = sys.argv[1:2] if __name__=="__main__" else []
HOME = FLAG==["--home-six"]
N = 6 if HOME else 4 if FLAG==["--four"] else 3
S = 36**(49 if N==4 else 37)
BYTES = 32 if N==4 else 24
SIDES = sorted((t for k in range(N+1) for t in combinations_with_replacement(range(1,7 if HOME else 24),k)),
               key=lambda t:t[::-1])
RANK = {x:i for i,x in enumerate(SIDES)}


def follow(t,d):
    if not t:
        return {()}
    if t[-1]<d:
        return {t[:-1]}
    result=set()
    for i,p in enumerate(t):
        if p>d or (p==d and t[-1]<=6):
            r=t[:i]+t[i+1:]+((p-d,) if p>d else ())
            result.add(tuple(sorted(r)))
    return result


def graph():
    one = [[tuple(RANK[u] for u in follow(s,d)) for s in SIDES] for d in range(1,7)]
    adj=[]
    for i,s in enumerate(SIDES):
        row=[]
        for d,e in ROLLS:
            x,y=one[d-1],one[e-1]
            res={k for j in x[i] for k in y[j]}
            if d==e:
                res={m for k in res for l in x[k] for m in x[l]}
            else:
                res.update(k for j in y[i] for k in x[j])
            require(res and (not i or max(res)<i),'DAG')
            row.append((1+(d!=e),tuple(res)))
        adj.append(row)
    return adj


def size(i):
    return len(SIDES) if HOME else comb(24-SIDES[i][-1]+N,N)


def limits():
    # Exclusive end of each record row, in records rather than bytes.
    start=[0]
    for i in range(1,len(SIDES)):
        start.append(start[-1]+size(i)-1)
    return start


def solve(path):
    adj=graph()
    v=[None]+[[(0,0,0,0)]+[None]*(size(i)-1) for i in range(1,len(SIDES))]
    def row(i,j):
        w=l=c=h=0
        opp=v[j]
        for n,ids in adj[i]:
            a,b,d,e=opp[ids[0]]
            for k in ids[1:]:
                aa,bb,dd,ee=opp[k]
                if aa<a:a=aa
                if bb<b:b=bb
                if dd<d:d=dd
                if ee<e:e=ee
            # Swap relative owner and take complements at the end.
            w+=n*a
            l+=n*e
            c+=n*d
            h+=n*b
        if w%36 or l%36 or c%36 or h%36:
            raise ArithmeticError('inexact average')
        w,l,c,h=S-w//36,S-l//36,S-c//36,S-h//36
        offer=min(S,2*l-S//2)
        v[i][j]=w,l,max(c,offer),max(h,offer)
    for i in range(1,len(v)):
        for j in range(1,min(i,len(v[i]))):
            row(i,j)
        for j in range(1,min(i+1,len(v[i]))):
            row(j,i)
    with open(path,'wb') as f:
        for r in v[1:]:
            for rec in r[1:]:
                f.write(b''.join(x.to_bytes(BYTES,'little') for x in rec))
    n={3:587926,4:10477351,6:851929}[N]
    require(Path(path).stat().st_size==n*BYTES*4,'size')
    print('exact races',len(SIDES),'sides',limits()[-1],'live pairs',S.bit_length(),'bits')


if __name__=='__main__':
    if len(sys.argv) not in (2,3) or (len(sys.argv)==3 and FLAG not in (["--four"],["--home-six"])):
        raise SystemExit("races.py [--four | --home-six] output")
    solve(sys.argv[-1])
