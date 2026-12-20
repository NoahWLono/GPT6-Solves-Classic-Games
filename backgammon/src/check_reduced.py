"""Independent reduced-board replay and query using counts and individual traces."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from pathlib import Path


def require(b,why):
    if not b:raise ValueError(why)


def expand(side):
    return tuple(i for i,count in enumerate(side) for _ in range(count))


def counts(x,bar):
    require(len(x)==2 and 0<=x[0]<=x[1]<=bar,'two sorted checker coordinates required')
    return tuple(x.count(i) for i in range(bar+1))


def traces(home,x,y,d,e):
    bar=4*home+1
    def go(a,b,dice,path):
        found=False
        for k,die in enumerate(dice):
            if k and die==dice[0]:continue
            for p in range(1,bar+1):
                if not a[p] or (a[bar] and p<bar):continue
                z=max(p-die,0)
                if z and b[bar-z]>=2:continue
                if z==0 and (any(a[home+1:]) or die>p and any(a[p+1:])):continue
                f=list(a)
                g=list(b)
                f[p]-=1
                f[z]+=1
                if z and g[bar-z]:
                    g[bar-z]-=1
                    g[bar]+=1
                found=True
                yield from go(tuple(f),tuple(g),dice[:k]+dice[k+1:],path+((p,z,die),))
        if not found:yield path,(expand(b),expand(a))
    results=list(go(counts(x,bar),counts(y,bar),(d,)*4 if d==e else (d,e),()))
    def quality(r):
        t=r[0]
        return len(t),t[0][2] if len(t)==1 else 0
    want=max(map(quality,results))
    return [r for r in results if quality(r)==want]


class Check:
    def __init__(self,path):
        hdr,*rows=[tuple(map(int,s.split())) for s in Path(path).read_text().splitlines()]
        self.home,self.faces,*self.scales=hdr
        self.bar=4*self.home+1
        require(len(self.scales)==2 and min(self.scales)>0,'scale')
        require(1<=self.home<=6 and 2<=self.faces<=min(6,self.bar-1),'unsupported rules')
        self.db={((a,b),(c,d)):(h,x,y) for a,b,c,d,h,x,y in rows}
        require(len(rows)==len(self.db),'duplicate')
        self.dice=list(product(range(1,self.faces+1),repeat=2))

    def lookup(self,pos,single):
        a,b=pos
        if b[-1]==0:
            lost=1 if 0 in a or single else 3 if a[-1]>3*self.home else 2
            return -lost*self.scales[single]
        return self.db[pos][1+single]

    def choices(self,pos,d,e):
        require(pos in self.db and (d,e) in self.dice,'invalid position or dice')
        return traces(self.home,*pos,d,e)

    def audit(self):
        sides=list(combinations_with_replacement(range(self.bar+1),2))[1:]
        valid={(a,b) for a,b in product(sides,repeat=2) if not
               set(i for i in a if 0<i<self.bar).intersection(self.bar-j for j in b)}
        require(valid==set(self.db),'coverage')
        stats=Counter()
        for pos,(h,x,y) in self.db.items():
            require(h>0 and all(abs(v)<=3*d for v,d in zip((x,y),self.scales)),('range',pos))
            total=[0,0]
            drift=0
            for d,e in self.dice:
                opts=self.choices(pos,d,e)
                ends={z for _,z in opts}
                require(ends and all(z[1][-1]==0 or z in self.db for z in ends),('closure',pos,d,e))
                stats['rolls']+=1
                stats['traces']+=len(opts)
                stats['choices']+=len(ends)>1
                stats['barred']+=not opts[0][0]
                drift+=max(self.db[z][0] if z in self.db else 0 for z in ends)
                for single in [False,True]:
                    total[single]-=min(self.lookup(z,single) for z in ends)
            mass=len(self.dice)
            require(drift+mass<=mass*h,('drift',pos))
            require(total==[mass*x,mass*y],('equation',pos))
        print('boards',len(valid),'worst expected turns <=',max(x[0] for x in self.db.values()),dict(stats))

    def query(self,pos,d,e):
        opts=self.choices(pos,d,e)
        for single in (False,True):
            scale=self.scales[single]
            trace,dest=min(opts,key=lambda tv:(self.lookup(tv[1],single),tv[0]))
            print('singles' if single else 'ordinary','pre-roll',Q(self.lookup(pos,single),scale))
            print('roll',d,e,'play',' '.join(f'{p}/{q}({die})' for p,q,die in trace) or 'dance',
                  'new board',dest,'roller equity',Q(-self.lookup(dest,single),scale))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('chart')
    parser.add_argument('--query',nargs=6,type=int,metavar=('X','Y','U','V','D','E'))
    opt=parser.parse_args()
    check=Check(opt.chart)
    if opt.query:
        a,b,c,d,u,v=opt.query
        check.query(((a,b),(c,d)),u,v)
    else:
        check.audit()
