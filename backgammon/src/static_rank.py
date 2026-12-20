"""Perfect ranking of live, unlocked, unlabelled static checker placements.

The top layer contains no turn, dice, match score or cube information.
Orient the board with the roller as the first side. Reachability is separate.
"""
from functools import lru_cache
from typing import NamedTuple
from rules import consistent


class State(NamedTuple):
    x: int
    y: int
    closed: bool
    waiting: bool=False


def points(s):
    for a in range(s.x+1):
        yield a,0
    for b in range(1,s.y+1):
        yield 0,b


def cut(p,s,a,b):
    made=a>=2 if p<=6 else b>=2 if p>=19 else True
    absent=p>6 or (a<2 and not b)
    return State(s.x-a,s.y-b,s.closed and made,s.waiting and absent)


def bars(n,s):
    for a in range(s.x+1):
        for b in range(s.y+1):
            if ((s.x<n or a) and (s.y<n or b) and not (s.closed and a and b)
                    and not (s.waiting and b)):
                yield a,b


@lru_cache(None)
def completions(n,p,s):
    if p==0:
        if s.waiting:
            return (s.x+1-(s.x==n))*(s.y<n)
        return (s.x+1-(s.x==n))*(s.y+1-(s.y==n))-(s.x*s.y if s.closed else 0)
    return sum(completions(n,p-1,cut(p,s,a,b)) for a,b in points(s))


def count(n=15,after=False):
    if type(n) is not int or not 1<=n<=15:
        raise ValueError('expected 1..15 original checkers')
    return completions(n,24,State(n,n,True,after))


def rank(board,n=15,after=False):
    size=count(n,after)
    if not consistent(board,n) or any(x[0]==n for x in board):
        raise ValueError('invalid, terminal or locked board')
    x,y=board
    result=0
    s=State(n,n,True,after)
    for p in range(24,0,-1):
        for a,b in points(s):
            t=cut(p,s,a,b)
            if (a,b)==(x[p],y[25-p]):
                s=t
                break
            result+=completions(n,p-1,t)
        else:
            raise ValueError('invalid point')
    result+=list(bars(n,s)).index((x[25],y[25]))
    if result>=size:raise ArithmeticError('rank bound')
    return result


def unrank(i,n=15,after=False):
    if type(i) is not int or not 0<=i<count(n,after):
        raise ValueError('board index out of range')
    x,y=[0]*26,[0]*26
    s=State(n,n,True,after)
    for p in range(24,0,-1):
        for a,b in points(s):
            t=cut(p,s,a,b)
            w=completions(n,p-1,t)
            if i<w:
                x[p]=a
                y[25-p]=b
                s=t
                break
            i-=w
        else:
            raise ArithmeticError('missing branch')
    x[25],y[25]=list(bars(n,s))[i]
    x[0],y[0]=s.x-x[25],s.y-y[25]
    return tuple(x),tuple(y)


def main():
    import argparse
    from rules import side
    from query import active,parse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--n',type=int,default=15)
    p.add_argument('--board',nargs=2,help='roller and opponent, distances in own coordinates')
    p.add_argument('--index',type=int)
    p.add_argument('--after',action='store_true',help='64-bit domain with the last-turn restriction')
    args=p.parse_args()
    n=args.n
    v=count(n,args.after)
    print('placements',v,'bits required',(v-1).bit_length())
    if args.board:
        print('index',rank(tuple(side(*parse(z),n=n) for z in args.board),n,args.after))
    if args.index is not None:
        a,b=unrank(args.index,n,args.after)
        print('roller',active(a),'opponent',active(b))


if __name__=='__main__':main()
