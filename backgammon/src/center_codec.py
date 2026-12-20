"""Lossless ordinary-center codec for the DSRC1 exact money prices.

Decode uses integer ceiling iteration in bounded stopping games. No
floating point, simultaneous-policy search or rational linear algebra.
The independent DSRC1 auditor remains the final check of the result.
"""
from argparse import ArgumentParser
from collections import deque
from pathlib import Path

from reduced import Game


def require(cond, what):
    if not cond:
        raise ValueError(what)


def encode(path, dest):
    with path.open() as f, dest.open('w') as out:
        tag,h,n,d = f.readline().split()
        require(tag=='DSRC1' and h in ('1','2'), 'header')
        print('DSZ1',h,n,d,file=out)
        g = Game(int(h),2)
        count = 0
        for board,line in zip(g.boards,f,strict=True):
            a,b,c,e,w,*x = map(int,line.split())
            require(((a,b),(c,e))==board and len(x)==8,'board order')
            gap = -x[6]-x[2]
            require(gap>=0,'crossed')
            count += int(bool(gap))
            print(x[2],*([gap] if gap else []),file=out)
    print('boards',len(g.boards),'positive center gaps',count,
          'bytes',path.stat().st_size,'to',dest.stat().st_size)


def iterate(g, den, stops, jacoby=False):
    """Name 0 maximizes and name 1 minimizes in fixed signs.
    A row may settle for its stop amount or can be forced to roll.
    """
    n = len(g.boards)
    N = 2*n
    readers = [[] for i in range(N)]
    graph = []
    for p in range(2):
        for row in g.graph:
            def code(k):
                if k>=0:
                    return (1-p)*n+k
                mult = 1 if jacoby else -k
                # Last 6 cells are (-3,-2,-1,+1,+2,+3) times den.
                return -mult-3 if p else mult-4
            items = tuple(tuple(map(code,opts)) for opts in row)
            for v in sorted({x for item in items for x in item if x>=0}):
                readers[v].append(len(graph))
            graph.append(items)
    x = [-3*den]*N+[k*den for k in (-3,-2,-1,1,2,3)]
    queue = deque(range(N))
    active = bytearray([1])*N
    changes = tests = 0
    while queue:
        k = queue.popleft()
        active[k] = 0
        tests += 1
        choose = max if k<n else min
        a,b,c = graph[k]
        raw = x[choose(a,key=x.__getitem__)] + 2*x[choose(b,key=x.__getitem__)] \
              + x[choose(c,key=x.__getitem__)]
        if stops[k] is not None:
            raw = choose(raw,4*stops[k])
        y = (raw+3)//4
        require(x[k]<=y<=3*den, 'iteration range')
        if y!=x[k]:
            changes += 1
            x[k] = y
            for i in readers[k]:
                if not active[i]:
                    queue.append(i)
                    active[i] = 1
    for k,(a,b,c) in enumerate(graph):
        choose = max if k<n else min
        raw = x[choose(a,key=x.__getitem__)] + 2*x[choose(b,key=x.__getitem__)] \
              + x[choose(c,key=x.__getitem__)]
        if stops[k] is not None:
            raw = choose(raw,4*stops[k])
        require(raw==4*x[k], ('not exact on encoded grid',k))
    print('Jacoby' if jacoby else 'owned','rows',N,'tested',tests,
          'changed',changes,flush=True)
    return x[:N]


def decode(path, dest):
    with path.open() as f:
        tag,h,counter,d = f.readline().split()
        require(tag=='DSZ1' and h in ('1','2'), 'header')
        h,counter,d = map(int,(h,counter,d))
        require(d>0 and 0<=counter<=2048, 'header range')
        g = Game(h,2)
        n = len(g.boards)
        center = [0]*(2*n)
        for i,line in zip(range(n),f,strict=True):
            lo,*extra = map(int,line.split())
            require(len(extra)<=1 and (not extra or extra[0]>0),'bad gap')
            hi = lo+sum(extra)
            require(-3*d<=lo<=hi<=3*d, 'center range')
            center[i] = lo
            center[i+n] = -hi
    black = iterate(g,d,center[:n]+[None]*n)
    white = iterate(g,d,[None]*n+center[n:])
    reply = [min(d,2*x) for x in white[:n]]+[max(-d,2*x) for x in black[n:]]
    jac = iterate(g,d,reply,True)
    weights,_ = g.drift()
    with dest.open('w') as out:
        print('DSRC1',h,counter,d,file=out)
        for i,(a,b) in enumerate(g.boards):
            print(*a,*b,weights[i],white[i],black[i],center[i],jac[i],
                  black[n+i],white[n+i],center[n+i],jac[n+i],file=out)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=('encode','decode'))
    parser.add_argument('source',type=Path)
    parser.add_argument('dest',type=Path)
    args = parser.parse_args()
    require(args.source.resolve()!=args.dest.resolve(),'separate paths required')
    (encode if args.mode=='encode' else decode)(args.source,args.dest)
