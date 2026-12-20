"""Strict reply reversals. Run only after both archives have passed full replay."""
from argparse import ArgumentParser
from itertools import combinations_with_replacement
from pathlib import Path
import struct

import numpy as np

from score_query import Scores,S
from right_policy import Rights


def compare(chart,owner,center):
    n,m=chart.n,chart.m
    if chart.mode!='late' or chart.cap!=64:
        raise ValueError('requires last-checker chart through 64')
    sides=sorted(combinations_with_replacement(range(26),n),key=lambda x:x[::-1])
    def read(base,right):
        arrays=[]
        for suffix in ('.last','.prev'):
            file=Path(str(base)+suffix)
            with file.open('rb') as f:
                magic,j,late,k,q,b,live,tag=struct.unpack('<8Q',f.read(64))
            if (magic,j,late,k%2,q,b,tag)!=(0x31525344 if right==0 else 0x31435344,n,1,len(arrays),S,m,right):
                raise ValueError('header')
            if file.stat().st_size!=64+8*(1 if right else 2)*live:
                raise ValueError('length')
            arrays.append(np.memmap(file,mode='r',offset=64,dtype='<i8',shape=(live,)))
        return arrays
    actualA=read(owner,0)
    actualCenter=read(center,2)
    occ=np.array([sum(1<<p for p in set(row) if 0<p<25) for row in sides],dtype=np.uint32)
    conflict=np.array([sum(1<<(25-p) for p in set(row) if 0<p<25) for row in sides],dtype=np.uint32)
    def show(x,y):
        return tuple(t for t in sides[x] if t),tuple(t for t in sides[y] if t)
    first=None
    initial=[]
    for stake in (1,2,4,8,16,32,64):
        t=chart.ids[0,0,0,stake,0 if stake==1 else -1]
        table=np.memmap(chart.folder/f'v{t}',mode='r',dtype='<i8',shape=(m,m,2))
        target=actualA if stake!=1 else actualCenter
        maximum=lower=rank=passTake=takePass=equality=0
        max_example=worst=None
        ties=[]
        for i in range(1,m,64):
            rows,cols=np.nonzero((conflict[i:i+64,None]&occ[1:])==0)
            rows+=i;cols+=1
            size=len(rows)
            u,v=table[rows,cols].T
            l,r=(a[rank:rank+size]-S-1 for a in target)
            rank+=size
            if (u>v).any() or (l>r).any() or max(abs(u).max(),abs(v).max(),abs(l).max(),abs(r).max())>S:
                raise ValueError('bad interval')
            near=np.maximum(u-r,l-v)
            far=np.maximum(r-u,v-l)
            at=int(near.argmax())
            if near[at]>lower:
                lower=int(near[at]);max_example=show(rows[at],cols[at])
            maximum=max(maximum,int(far.max()))
            if stake==1:continue
            full=(l>S//2).astype(int)-(r<S//2).astype(int)
            limited=(u>S//2).astype(int)-(v<S//2).astype(int)
            passTake+=int(((limited==1)&(full==-1)).sum())
            takePass+=int(((limited==-1)&(full==1)).sum())
            if stake==2:
                initial.extend(show(rows[j],cols[j]) for j in np.flatnonzero(limited*full==-1))
            equality+=int(((limited==0)|(full==0)).sum())
            for j in np.flatnonzero((limited==0)|(full==0)):
                if len(ties)>=12:break
                ties.append((show(rows[j],cols[j]),tuple(map(int,(u[j]-S//2,v[j]-S//2,
                                                                l[j]-S//2,r[j]-S//2)))))
            remaining=(chart.cap//stake).bit_length()-1
            wrong=(u>r) if remaining%2 else (v<l)
            if wrong.any():
                raise ValueError('parity order')
            # Loss on adopting the unlimited strategy in the capped game.
            gap=np.maximum(np.where(full==-1,2*u-S,0),np.where(full==1,S-2*v,0))
            best=int(gap.argmax())
            if gap[best]>0 and (worst is None or gap[best]>worst[0]):
                worst=int(gap[best]),show(rows[best],cols[best]),tuple(map(int,(u[best],v[best],l[best],r[best])))
        if rank!=len(target[0]):
            raise ValueError('coverage')
        print('stake',stake,'boards',rank,'maxAbsGap',lower,maximum,'in units 2^-56',max_example)
        if stake>1:
            print('cappedPassLiveTake',passTake,'cappedTakeLivePass',takePass,'atThreshold',equality)
            if len(ties)!=equality or any((l,r)!=(0,0) or
                                          ((u,v)!=(0,0) and u<=0<=v)
                                          for _,(u,v,l,r) in ties):
                raise ValueError('threshold comparison still open')
            if first is None:first=[board for board,_ in ties]
            if first!=[board for board,_ in ties]:raise ValueError('unlimited tie mismatch')
            print('unlimited ties',len(ties),'joint ties',sum(not any(z) for _,z in ties))
            if stake in (2,64):print('tie boards and offsets',ties)
            if worst:
                cause=chart.ids[0,0,0,stake//2,0 if stake==2 else 1]
                print('capped initial decision',chart.decision(cause,*worst[1]))
            print('max witnessed capped loss and board, capped and unlimited A',worst,flush=True)
    rights=Rights(owner,center)
    try:
        current=chart.ids[0,0,0,1,0]
        both=0
        for x,y in initial:
            a,v,r,p=chart.decision(current,x,y)
            b,w,s,q=rights.decision(2,x,y)
            strict=p[3][0]*36>r[1] and q[2][0]>s[1]
            if (p[0],q[0])!=('take','pass'):raise ValueError('reply mismatch')
            both+=strict
            print('center reversal',x,y,a,b,'bothStrictOffers',strict)
        print('strict under both',both,'of',len(initial))
    finally:
        rights.close()


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('chart')
    p.add_argument('owner')
    p.add_argument('center')
    a=p.parse_args()
    s=Scores(a.chart)
    try:
        compare(s,a.owner,a.center)
    finally:
        s.close()
