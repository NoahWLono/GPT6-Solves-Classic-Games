"""Exact two-man reduced-board backgammon. Each side includes zero slots for off."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement as pairs,product
from math import lcm
from pathlib import Path

from eliminate import solve


class Game:
    def __init__(self,home=2,faces=2):
        if not (1<=home<=6 and 2<=faces<=min(6,4*home)):raise ValueError('variant')
        self.home=home
        self.bar=4*home+1
        self.faces=faces
        self.rolls=list(pairs(range(1,faces+1),2))
        self.dice=[1+(d!=e) for d,e in self.rolls]
        self.sides=list(pairs(range(self.bar+1),2))[1:]
        self.boards=[(x,y) for x,y in product(self.sides,repeat=2)
                     if all(not 0<p<self.bar or self.bar-p not in y for p in x)]
        self.index={p:i for i,p in enumerate(self.boards)}
        self.graph=[[self.endpoints(s,d,e) for d,e in self.rolls] for s in self.boards]
        self.singles.cache_clear()

    @lru_cache(None)
    def singles(self,board,d):
        x,y=board
        moves=set()
        for i,p in enumerate(x):
            if not p or self.bar in x and p!=self.bar:continue
            q=max(0,p-d)
            if not q and (x[-1]>self.home or (p<d and p!=x[-1])):continue
            other=self.bar-q
            z=y
            if q and other in y:
                if y[0]==y[1]:continue
                z=(y[1-y.index(other)],self.bar)
            moves.add((tuple(sorted((q,x[1-i]))),z))
        return moves

    def score(self,y):
        return 1 if not y[0] else 3 if y[-1]>=self.bar-self.home else 2

    def endpoints(self,s,d,e):
        options=[]
        for roll in ([(d,)*4] if d==e else [(d,e),(e,d)]):
            reach={s}
            steps=0
            for die in roll:
                nexts={u for b in reach for u in self.singles(b,die)}
                if not nexts:break
                reach=nexts
                steps+=1
            options.append(((steps,roll[0] if steps==1 else 0),reach))
        best=max(r for r,_ in options)
        return tuple(sorted({self.index[y,x] if x[-1] else -self.score(y)
                             for rank,ends in options if rank==best for x,y in ends}))

    def drift(self,limit=500):
        n=len(self.graph)
        h=[0]*(n+3)
        m=self.faces**2
        # h >= 1 + E[max h'] at every live board. Terminal h is zero.
        for t in range(1,limit+1):
            z=[1+(sum(w*max(h[j] for j in reach) for w,reach in zip(self.dice,row))
                   +m-1)//m for row in self.graph]+[0,0,0]
            if z==h:return z[:n],t
            h=z
        raise ArithmeticError(('drift not certified',limit,max(h)))

    def exact(self,*,single=False,prec=88,limit=350):
        """Use approximate proposals, then exact policy substitution and comparison."""
        n=len(self.graph)
        m=self.faces**2
        scale=2**prec
        prize=[-1,-1,-1] if single else [-3,-2,-1]
        v=[0]*n+[x*scale for x in prize]
        previous=None
        tried=set()
        for t in range(1,limit+1):
            p=[tuple(min(opts,key=lambda j:(v[j],j)) for opts in row) for row in self.graph]
            if (p==previous or t in [20,60,150,limit]) and tuple(p) not in tried:
                tried.add(tuple(p))
                rows=[]
                for i,ends in enumerate(p):
                    a=Counter({i:m})
                    b=0
                    for j,w in zip(ends,self.dice):
                        if j<0:b-=w*prize[j]
                        else:a[j]+=w
                    rows.append((a,b))
                z,stats=solve(rows)
                z.extend(map(Q,prize))
                if all(m*z[i]==-sum(w*min(z[j] for j in opts) for w,opts in zip(self.dice,row))
                       for i,row in enumerate(self.graph)):
                    return z[:n],dict(**stats,rounds=t,proposals=len(tried))
            v=[-sum(w*v[j] for w,j in zip(self.dice,ends))//m for ends in p]+v[n:]
            previous=p
        raise ArithmeticError('proposal limit exceeded')

    def write(self,name):
        h,k=self.drift()
        print('boards',len(self.graph),'maxTurnsBound',max(h),'driftSteps',k,flush=True)
        values=[]
        scales=[]
        for single in (False,True):
            x,stats=self.exact(single=single)
            d=lcm(*(v.denominator for v in x))
            values.append([v.numerator*(d//v.denominator) for v in x])
            scales.append(d)
            start=(self.bar-2,self.bar-1)
            i=self.index[start,start]
            cn=sum(self.dice[q]*-min((x[j] if j>=0 else Q(-1 if single else j))
                    for j in opts) for q,opts in enumerate(self.graph[i]) if self.dice[q]==2)
            print('single',single,'bits',d.bit_length(),'conditionalOpening',
                  cn/(self.faces*(self.faces-1)),stats,flush=True)
        with Path(name).open('w') as f:
            print(self.home,self.faces,*scales,file=f)
            for (x,y),w,a,b in zip(self.boards,h,*values):
                print(*x,*y,w,a,b,file=f)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('home',type=int)
    parser.add_argument('faces',type=int)
    parser.add_argument('output')
    t=parser.parse_args()
    Game(t.home,t.faces).write(t.output)
