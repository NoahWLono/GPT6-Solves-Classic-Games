"""Query an interval database and recover legal checker traces for each decision."""
import argparse
import mmap
import struct
from fractions import Fraction
from math import comb
from rules import plays, side, consistent, multiplier
from verify import boards, ROLLS
from storage import Reader


def encode(points, n):
    return sum(comb(p+i-1,i) for i,p in enumerate(sorted([0]*(n-len(points))+list(points)),1))


def active(s):
    return tuple(i for i in range(1,26) for _ in range(s[i]))


def parse(s):
    return tuple(sorted(map(int,s.replace('bar','25').split(','))))


class Database:
    """Cubeless. Mode home uses the 15-checker six-point matrix, contact uses n total."""
    def __init__(self,path,mode,n):
        self.n=n
        self.mode=mode
        if mode=='home':
            self.ids={t:i for i,t in enumerate(boards(n))}
            self.size=len(self.ids)
            self.scale=2**30-1
            self.total=15
            self.reader=Reader(path,self.size,4,1)
        else:
            self.size=comb(25+n,n)
            self.scale=2**56
            self.total=n
            with open(path,'rb') as f:
                self.v=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
            if len(self.v)!=self.size**2*16:
                raise ValueError('matrix length')

    def close(self):
        if self.mode=='home':self.reader.close()
        else:self.v.close()

    def interval(self,x,y):
        if self.mode=='home':
            w,=self.reader.get(self.ids[x],self.ids[y])
            return Fraction(w-33,self.scale),Fraction(w+33,self.scale)
        offset=16*(encode(x,self.n)*self.size+encode(y,self.n))
        a,b=struct.unpack_from('<qq',self.v,offset)
        return Fraction(a,self.scale),Fraction(b,self.scale)

    def options(self,x,y,dice):
        board=side(*x,n=self.total),side(*y,n=self.total)
        if not consistent(board,self.total) or not x or not y:
            raise ValueError("expected two live, disjoint sides")
        groups={}
        for trace,(a,b) in plays(board,dice):
            if (a,b) in groups:
                continue
            if a[0]==self.total:
                lo=hi=Fraction(1 if self.mode=="single" else multiplier(b))
            else:
                opp=self.interval(active(b),active(a))
                lo,hi=-opp[1],-opp[0]
            groups[a,b]=(lo,hi,trace)
        return sorted(groups.values(),reverse=True)

    def opening(self):
        if self.mode not in ('contact','single'):
            raise ValueError('contact only')
        start=tuple(range(25-self.n,25))
        opts=[self.options(start,start,r) for r in ROLLS if r[0]!=r[1]]
        return tuple(sum(max(o[i] for o in group) for group in opts)/15 for i in (0,1))


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('mode',choices=['home','contact','single'])
    ap.add_argument('n',type=int)
    ap.add_argument('file')
    ap.add_argument('x',nargs='?',help='roller, comma-separated distances')
    ap.add_argument('y',nargs='?',help='opponent, own distances')
    ap.add_argument('--dice',nargs=2,type=int)
    args=ap.parse_args()
    db=Database(args.file,args.mode,args.n)
    try:
        if args.x is None and args.y is None:
            print('opening winner conditional equity',*db.opening())
        else:
            x,y=parse(args.x),parse(args.y)
            if not x or not y or not consistent((side(*x,n=db.total),side(*y,n=db.total)),db.total):
                raise ValueError('not a live position')
            print('roller equity',*db.interval(x,y))
            if args.dice:
                opts=db.options(x,y,tuple(args.dice))
                for i,(l,h,trace) in enumerate(opts):
                    print('choose' if i==0 else 'excluded' if h<opts[0][0] else 'unresolved',
                          l,h, ' '.join(f'{p.source}/{p.target}({p.die})' for p in trace) or 'dance')
    finally:
        db.close()
