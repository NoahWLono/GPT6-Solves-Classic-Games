"""Check inclusion of both wide owned intervals in the coarse box."""
from argparse import ArgumentParser
from pathlib import Path
import struct
import numpy as np


def read(base,suffix,kind,meta):
    path=Path(base+'.'+suffix)
    with path.open('rb') as f:
        magic,n,late,k,q,m,live,tag=struct.unpack('<8Q',f.read(64))
    if (magic,k%2,tag)!=(0x31525344,int(suffix=='prev'),0) or late not in (0,1):
        raise ValueError('DSR1 header')
    if k<1 or q!=(2**56 if kind==8 else 2**(27+late)):
        raise ValueError('precision')
    if path.stat().st_size!=64+2*live*kind:
        raise ValueError('length')
    meta.add((n,late,m,live))
    return np.memmap(path,dtype='<u'+str(kind),mode='r',offset=64),q,k


def check(coarse,wide):
    meta=set()
    for suffix in ('last','prev'):
        c,q,a=read(coarse,suffix,4,meta)
        w,s,b=read(wide,suffix,8,meta)
        if suffix=='last':cutoffs=(a,b)
        if len(meta)!=1 or (a+(suffix=='prev'),b+(suffix=='prev'))!=cutoffs:
            raise ValueError('metadata')
        inc=1 if suffix=='last' else -1
        low=None
        count=0
        for i in range(0,len(w),2**18):
            cc=c[i:i+2**18].astype('i8')
            ww=w[i:i+2**18].astype('i8')
            if cc.min()<1 or cc.max()>6*q+1 or ww.min()<1 or ww.max()>6*s+1:
                raise ValueError('range')
            diff=inc*(ww-1-(cc-1)*(s//q))
            count+=np.count_nonzero(diff<0)
            low=min(int(diff.min()),low) if low is not None else int(diff.min())
        print(coarse,wide,cutoffs,suffix,'compared',len(w),'minSlack',low,'violations',count,flush=True)
        if count:raise ValueError('not contained')


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('coarse')
    p.add_argument('wide')
    args=p.parse_args()
    check(args.coarse,args.wide)
