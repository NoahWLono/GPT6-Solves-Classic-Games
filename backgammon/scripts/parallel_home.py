"""Read the packed Lean home certificate. Show every optimal endpoint and one
legal full-board trace per endpoint, at two away against one after Crawford."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
import re

from query import active, parse
from rules import plays, side
from verify import boards, endpoints, require, ROLLS, read_file


class Chart:
    def __init__(self,n):
        source=Path(f'DoubleSix/Parallel{n}Data.lean').read_text()
        def block(key):
            return source.split('private def '+key+' : ',1)[1].split(':= ',1)[1].split('\n\n',1)[0]
        self.s=[tuple(s) for s in json.loads(block('shapes'))]
        require(self.s==boards(n),'index order')
        self.steps=[None,*endpoints(self.s)]
        self.slot=1+int(re.search(r'def bits := (\d+)',source)[1])
        self.mask=(1<<self.slot)-1
        self.q=int(re.search(r'def half := (\d+)',source)[1])
        self.c=[int(z,16) for z in re.findall(r'0x[\da-f]+',block('values'))]
        require(len(self.c)==len(self.s) and self.q>0,'column count')
        require(all(0<=x<1<<(self.slot*(len(self.s)-1)) for x in self.c),'excess bits')
        require(all(self.digit(0,j)==2*self.q for j in range(1,len(self.s))),'terminal')
        self.rank={s:j for j,s in enumerate(self.s)}

    def digit(self,k,j):
        return (self.c[k]>>(self.slot*(j-1)))&self.mask

    @lru_cache(maxsize=10000)
    def leader(self,i,j):
        return sum((1+(d!=e))*max(self.q,max(self.digit(k,j) for k in opts))
                   for (d,e),opts in zip(ROLLS,self.steps[i],strict=True))

    def prizes(self,j,k):
        a=self.digit(k,j)
        return 36*a,36*max(a,self.q),72*self.q-self.leader(j,k) if k else 36*self.q

    def show(self,a,b,dice):
        i,j=self.rank[a],self.rank[b]
        t=72*self.q
        win=36*(2*self.q-self.digit(j,i))
        lead=self.leader(i,j)
        delay=sum((1+(d!=e))*max(self.prizes(j,k)[2] for k in opts)
                  for (d,e),opts in zip(ROLLS,self.steps[i],strict=True))
        before=min(win,t//2)
        require(delay<=36*before,'offer')
        print('roller match probabilities, home distances',a,'against',b)
        print('decisive',Q(win,t),'leader at center',Q(lead,t))
        print('trailer at center',Q(before,t),'if no offer',Q(delay,36*t))
        reply='take' if 2*win<t else 'pass' if 2*win>t else 'take or pass'
        print('double' if 36*before>delay else 'double or roll','| reply',reply)
        g=(side(*a),side(*b))
        for r in [tuple(dice)] if dice else ROLLS:
            legal={}
            for path,z in plays(g,r):
                require(z[1]==g[1],'unexpected hit')
                k=self.rank[active(z[0])]
                legal.setdefault(k,' '.join(f'{step.source}/{step.target}' for step in path))
            require(sorted(legal)==self.steps[i][ROLLS.index(tuple(sorted(r)))],'menu')
            print('roll',*r)
            for p,name in enumerate(['accepted','leader','trailer no offer']):
                v={k:self.prizes(j,k)[p] for k in legal}
                m=max(v.values())
                for k in sorted(v):
                    if m==v[k]:print(name,Q(m,t),self.s[k],legal[k])

    def compare(self):
        # Independent scalar cross-check against the six-left archive.
        keys={i:self.rank[s] for i,s in enumerate(boards(6)) if s and s in self.rank}
        m=len(self.s)
        seen=bytearray(m*m)
        with read_file('certs/win6.txt.xz') as f:
            mode,n,count,exp=f.readline().split()
            require((mode,n,count)==('win','6','924'),'header')
            scale=36**int(exp)
            for line in f:
                a,b,z,_=line.split(maxsplit=3)
                i,j=keys.get(int(a)),keys.get(int(b))
                if i and j:
                    require(not seen[m*i+j],'duplicate pair')
                    require(2*self.q*int(z,16)==(2*self.q-self.digit(j,i))*scale,(i,j))
                    seen[m*i+j]=1
        require(sum(seen)==(m-1)**2,'missing pairs')
        print('live sides',m-1,'win6 exact matches',sum(seen),'bits',self.slot,'half',self.q)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int,choices=range(4,7))
    p.add_argument('layouts',type=parse,nargs='*')
    p.add_argument('--check',action='store_true')
    p.add_argument('--dice',type=int,nargs=2,choices=range(1,7))
    a=p.parse_args()
    if not Path(f'DoubleSix/Parallel{a.n}Data.lean').is_file():
        p.error('no data module at this size')
    c=Chart(a.n)
    if a.check and not a.layouts and not a.dice:
        c.compare()
    elif not a.check and len(a.layouts)==2 and all(s and s in c.rank for s in a.layouts):
        c.show(*a.layouts,a.dice)
    else:
        p.error('use --check, or two nonempty comma-separated home layouts')
