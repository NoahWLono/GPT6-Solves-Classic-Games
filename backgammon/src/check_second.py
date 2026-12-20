"""Exact independent replay for one original checker, n-away vs two-away.

The opponent may offer from the center. Both possible ownerships at two
are covered, along with the possible trailer redouble to four.
"""
import argparse
from collections import Counter
import json
import lzma
from math import lcm
from pathlib import Path
from tempfile import TemporaryDirectory

from check_post_family import Grid,plan,check,Q,positions,terms,verify
from check_mini import Replay


def inputs(path):
    cfg=json.loads((path/'plan').read_text())
    check(cfg['format']=='second-v1' and len(cfg['tables'])>=6,'second plan')
    return cfg['tables']


def prices(root,limit):
    index=json.loads(lzma.decompress((root/'post1.index.xz').read_bytes()))
    P=[Q(1)]+[Q(int(a,16),int(b,16)) for a,b in index['prefix']]
    first=index['first']
    c=list(map(int,(root/'post1.poly').read_text().split()))
    h=[Q(c[j],-c[0]) for j in range(1,7)]
    check(len(c)==7 and min(h)>=0 and sum(h)<=1 and c[5]==0,'coefficients')
    for n in range(first,max(limit+1,len(P))):
        value=sum(h[j-1]*P[n-j] for j in range(1,7))
        if n<len(P):check(value==P[n],('recurrence',n))
        else:P.append(value)
    return first,P,h


class Record(Grid):
    def __init__(self,*args,**kwargs):
        self.trace=bytearray()
        super().__init__(*args,**kwargs)

    def move(self,c,p,s,roll):
        value,(x,y)=super().move(c,p,s,roll)
        self.trace.extend((x,y))
        return value,(x,y)

    def decision(self,c,p,s):
        act=super().decision(c,p,s)
        self.trace.extend(act.encode('ascii')+b'\0')
        return act


class PositionSet:
    def __init__(self,root,second,n,first,P):
        self.n=n
        cfg=plan(root/'postfamily')
        name=cfg['prefix'][n-1] if n<first else cfg['tail']
        self.name=second[n-2]
        self.D=lcm(*(t.denominator for t in P[max(0,n-12):n]))
        self.payout=[int(P[max(0,n-j)]*self.D) for j in range(1,13)]
        self.base=Record(root/'postfamily'/name,stack=self.payout[:6])
        self.high=Record(root/'second'/self.name,stack=self.payout[1::2],allow=n>2)
        self.craw=self.base.opening(0)

    def leader(self,s):
        # Trailer maximizes when replying to a leader offer. The leader
        # minimizes and may choose to roll on equality.
        take=self.high.db[1,1,s]*(30*self.base.d)
        drop=self.craw*self.high.d
        roll=self.base.db[1,1,s]*(30*self.high.d)
        check(roll<=max(take,drop),('leader has profitable offer',self.n,s))
        return 'take' if take>=drop else 'pass'

    def verify(self,P,ref):
        n=self.n
        if n==2:check(self.craw==15*self.D*self.base.d,'two-away Crawford fairness')
        # Scalar Bellman checks use the independently generated moves.
        # Covers the two owner choices at 2 and the dead leader-owned 4.
        for code,g,c,stake,owner in [
                ('center',self.base,1,1,None),('two-L',self.base,2,2,1),
                ('two-T',self.high,1,2,0),('four-L',self.high,2,4,1)]:
            if n==2 and stake==4:continue
            for p in (0,1):
                if ref and n<=5:
                    key=(2,n) if p else (n,2)
                    k=key+(0,stake,0 if owner is None else (1 if p==owner else -1))
                    reference=ref.table[k]
                for s in positions:
                    g.decision(c,p,s)
                    if code=='center' and p==1:
                        g.trace.append(int(self.leader(s)=='take'))
                    if ref and n<=5:
                        got=Q(g.db[c,p,s],g.d*self.D)
                        check(2*got-1==(1-2*p)*reference[s],('mini',k,s))
        opening=self.base.opening(1)
        check(Q(opening,30*self.base.d*self.D)==P[n],('opening',n))
        return self.name,bytes(self.base.trace),bytes(self.high.trace)


def audit(root):
    with TemporaryDirectory() as tmp:
        rebuilt=Path(tmp)/'index.xz'
        verify(root/'postfamily',root/'post1.poly',root/'match5.xz',rebuilt)
        check(lzma.decompress(rebuilt.read_bytes())==
              lzma.decompress((root/'post1.index.xz').read_bytes()),'index')
    tables=inputs(root/'second')
    limit=len(tables)+1
    first,P,h=prices(root,limit)
    ref=Replay(root/'match5.xz',0,5,False)
    run=0
    prev=None
    for n in range(2,limit+1):
        r=PositionSet(root,tables,n,first,P)
        sig=r.verify(P,ref)
        run=run+1 if sig==prev else 1
        prev=sig
        print('second score',n,'identical decisions',run,'signature bytes',
              len(sig[1])+len(sig[2]),flush=True)
    start=limit-run+1
    check(run>=6 and limit+1-12>=first and limit-5>=first,'insufficient seeds')
    # All awards and the leader-pass price C_n are linear combinations of
    # P[n-j] with 1 <= j <= 12. These inputs obey the same nonnegative
    # recurrence at n >= first+12. Thus every local weak inequality in the
    # last six equal strategy signatures continues forever.
    print('stationary from',start,'recurrence valid at every input from',first+12,
          'first unchecked score',limit+1,'direct contexts',2*(4*(limit-1)-1))
    return start


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,default=Path('certs'))
    result=audit(ap.parse_args().root)
