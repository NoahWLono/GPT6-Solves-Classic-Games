"""Certified signed money bounds and greedy actions in six-point homes.

The U-only certificate reconstructs each L by one pass over successor U
records. Entries are verified separately by check_homecube. No lookahead
assumption, neural network, or simulated dice are used.
"""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import mmap
from pathlib import Path
import struct
import subprocess
from query import parse,active
from rules import side,plays,multiplier
from verify import boards,ROLLS

UNIT=16383
RIGHTS=('theirs','ours','center','jacoby')


class Reader:
    """Random access to a raw or seekable DSC1 matrix."""
    def __init__(self,path,size,word,fields):
        self.n=size
        self.pipe=None
        self.data=None
        p=Path(path)
        if p.suffix=='.dsc':
            with p.open('rb') as f:
                if struct.unpack('<4sIII',f.read(16))!=(b'DSC1',size,word,fields):
                    raise ValueError('matrix header')
            helper=Path(__file__).resolve().parents[1]/'build/codec'
            self.pipe=subprocess.Popen([helper,'stream',str(p)],stdin=subprocess.PIPE,
                                       stdout=subprocess.PIPE,text=True)
        else:
            self.fmt=struct.Struct('<'+('h' if word==2 else 'i')*fields)
            if p.stat().st_size!=size*size*self.fmt.size:raise ValueError('matrix size')
            with p.open('rb') as f:
                self.data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)

    @lru_cache(65536)
    def get(self,a,b):
        if self.pipe:
            self.pipe.stdin.write(f'{a} {b}\n')
            self.pipe.stdin.flush()
            line=self.pipe.stdout.readline()
            if not line:raise ValueError("DSC1 decoder stopped")
            return tuple(map(int,line.split()))
        return self.fmt.unpack_from(self.data,self.fmt.size*(b*self.n+a))

    def close(self):
        self.get.cache_clear()
        if self.data is not None:self.data.close()
        if self.pipe:
            self.pipe.stdin.close()
            self.pipe.stdout.close()
            if self.pipe.wait():raise RuntimeError('decoder error')


class Home:
    def __init__(self,owned,n=15,center=None,jacoby=False):
        self.n=n
        self.rows=boards(n)
        self.rank={x:i for i,x in enumerate(self.rows)}
        self.by_owner=Reader(owned,len(self.rows),2,2)
        self.cent=Reader(center,len(self.rows),2,1) if center else None
        self.right=3 if jacoby else 2

    def close(self):
        self.by_owner.close()
        if self.cent:self.cent.close()
        self.next.cache_clear()
        self.roll_floor.cache_clear()

    def upper(self,a,b,r):
        if not b:
            return -UNIT*(2 if len(self.rows[a])==15 and r!=3 else 1)
        if r<2:
            return self.by_owner.get(a,b)[r]
        if self.cent and r==self.right:
            return self.cent.get(a,b)[0]
        raise ValueError('need a matching center file')

    @lru_cache(8192)
    def next(self,a,d,e):
        # The opponent does not interact in the home-board DAG.
        seen={}
        for trace,(x,_) in plays((side(*self.rows[a]),side(1)),(d,e)):
            seen.setdefault(self.rank[active(x)],trace)
        return seen

    @lru_cache(65536)
    def roll_floor(self,a,b,r):
        swap=(1,0,2,3)[r]
        return -sum((1+(d!=e))*min(self.upper(b,z,swap) for z in self.next(a,d,e))
                    for d,e in ROLLS)//36

    def lower(self,a,b,r):
        if not b:return self.upper(a,b,r)
        base=self.roll_floor(a,b,r)
        return base if r==0 else max(base,min(UNIT,2*self.roll_floor(a,b,0)))

    def report(self,x,y,r,dice):
        if not x or not y or x not in self.rank or y not in self.rank:
            raise ValueError('two live six-point homes within the selected checker count required')
        a,b=self.rank[x],self.rank[y]
        lo,hi=self.lower(a,b,r),self.upper(a,b,r)
        print('pre-roll unit equity',Q(lo,UNIT),Q(hi,UNIT))
        if r:
            double=min(UNIT,2*self.lower(a,b,0))>self.roll_floor(a,b,r)
            print('choose','double' if double else 'roll','response to a legal offer',
                  'take' if 2*self.upper(a,b,0)<=UNIT else 'pass')
        else:print('roll, no legal offer')
        if dice:
            s=(1,0,2,3)[r]
            choices=sorted((-self.upper(b,z,s),-self.lower(b,z,s),tr)
                           for z,tr in self.next(a,*dice).items())[::-1]
            for i,(l,h,tr) in enumerate(choices):
                print('choose' if not i else 'excluded' if h<choices[0][0] else 'unresolved',
                      Q(l,UNIT),Q(h,UNIT),' '.join(f'{t.source}/{t.target}({t.die})' for t in tr))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('owned')
    p.add_argument('x')
    p.add_argument('y')
    p.add_argument('--n',type=int,default=15)
    p.add_argument('--cube',choices=RIGHTS,default='ours')
    p.add_argument('--center-file')
    p.add_argument('--dice',nargs=2,type=int)
    args=p.parse_args()
    db=Home(args.owned,args.n,args.center_file,args.cube=='jacoby')
    try:
        db.report(parse(args.x),parse(args.y),RIGHTS.index(args.cube),args.dice)
    finally:
        db.close()
