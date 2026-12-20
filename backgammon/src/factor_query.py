"""Read a pair of independently checked wide grids and the associated correction table."""
from argparse import ArgumentParser
from bisect import bisect_left
from contextlib import closing
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
import lzma
from math import comb
import mmap
from pathlib import Path
import struct

from query import encode,parse
from policy import Policy,trace_text

S=2**56
D=36**12


def priority(corrected,raw,index):
    return corrected,raw,index


class RowIndex(Policy):
    def make_index(self,live):
        n,m=self.n,self.m
        self.sides=sorted(combinations_with_replacement(range(26),n),key=lambda a:a[::-1])
        self.offset=[0]*m
        self.blocked=[()]*m
        total=0
        for i,row in enumerate(self.sides):
            if not i:continue
            bad=tuple(sorted({25-p for p in row if 0<p<25}))
            self.blocked[i]=bad
            self.offset[i]=total
            total+=comb(n+25-len(bad),n)-1
        if total!=live:raise ValueError('coverage')

    def location(self,i):
        a,b=divmod(i,self.m)
        if not (0<a<self.m and b):raise ValueError('unindexed side')
        bad=self.blocked[a]
        y=self.sides[b]
        if any(p in bad for p in y):raise ValueError('occupied point')
        rel=tuple(p-bisect_left(bad,p) for p in y)
        return self.offset[a]+encode(rel,self.n)-1


class PackedPolicy(RowIndex):
    def __init__(self,base,proof=None):
        self.db=[]
        try:
            for suffix in ('.prev','.last'):
                with open(str(base)+suffix,'rb') as f:
                    src=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
                    self.db.append(src)
                magic,n,late,k,scale,bias,m,live=struct.unpack_from('<8Q',src,0)
                if not (magic==0x32465344 and 1<=n<=4 and late in (0,1) and scale==S
                        and bias==(1 if late else 3)*S+1 and m==comb(n+25,n)
                        and len(src)==64+8*live):
                    raise ValueError('grid format')
                header=(n,late,bias,m,live)
                if suffix=='.prev':
                    previous=k
                    saved=header
                elif k!=previous+1 or header!=saved:
                    raise ValueError('inconsistent pair')
            if previous%2:self.db.reverse()
            self.n=n
            self.m=m
            self.bias=bias
            self.mode='single' if late else 'contact'
            self.make_index(live)
            self.refined={}
            proof=Path(str(base)+'.delta') if proof is None else Path(proof)
            with (lzma.open if proof.suffix=='.xz' else open)(proof,'rt') as f:
                previous=0
                for line in f:
                    i,z=map(int,line.split())
                    if not previous<i<m*m or not i%m or i<m or z<0:
                        raise ValueError('correction format')
                    self.refined[i]=z
                    previous=i
        except BaseException:
            self.close()
            raise

    def close(self):
        for src in self.db:src.close()
        self.base.cache_clear()

    @lru_cache(maxsize=4096)
    def base(self,i):
        if 0<=i<3:
            return (-S*(1 if self.mode=='single' else 1+i),)*2
        p=64+8*self.location(i)
        lower,upper=(struct.unpack_from('<Q',src,p)[0]-self.bias for src in self.db)
        if not 1-self.bias<=lower<=upper<self.bias:raise ValueError('price interval')
        return lower,upper

    def value(self,i):
        l,r=self.base(i)
        if i in self.refined:
            v=self.refined[i]
            if v>(r-l)*D:raise ValueError('correction outside interval')
            x=Q(l*D+v,S*D)
            return x,x
        return Q(l,S),Q(r,S)

    def choice(self,x,y,dice):
        legal=self.endpoints(x,y,dice)
        k=min(legal,key=lambda i:priority(self.value(i)[1],self.base(i)[1],i))
        l,r=self.value(k)
        return k,legal[k],(-r,-l)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('base')
    p.add_argument('roller',nargs='?',type=parse)
    p.add_argument('opponent',nargs='?',type=parse)
    p.add_argument('--opening',action='store_true')
    p.add_argument('--dice',nargs=2,type=int,choices=range(1,7))
    p.add_argument('--proof')
    args=p.parse_args()
    with closing(PackedPolicy(args.base,args.proof)) as db:
        if args.opening:
            if args.roller or args.opponent or (args.dice and args.dice[0]==args.dice[1]):
                p.error('invalid opening')
            x=y=tuple(range(25-db.n,25))
            value=db.opening()
            print('conditional on winning the toss',*value)
        else:
            x,y=args.roller,args.opponent
            if not x or not y:p.error('two live sides required')
            value=db.value(db.index(x,y))
            print('roller equity',*value)
        print('midpoint',float(sum(value)/2))
        if args.dice:
            i,t,interval=db.choice(x,y,tuple(args.dice))
            print('play',trace_text(t),'child',i,'equity',*interval)


if __name__=='__main__':main()
