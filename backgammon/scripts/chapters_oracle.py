"""Compare every one-checker value against independent exact certificates."""
import argparse
from pathlib import Path
from struct import unpack_from
from check_mini import Replay


def compare(folder):
    lines=Path(folder,'plan').read_text().splitlines()
    signature,n,mode,size,count,tables=lines[0].split()
    if (signature,n) != ('DSCH1','1') or mode not in ('match','money'):raise ValueError('mode')
    limit=int(size)
    mapping={}
    for l in lines[1:int(count)+1]:
        *k,t=map(int,l.split())
        mapping[tuple(k)]=t
    checked=set()
    total=0
    width=0
    for jacoby in range(1 if mode=='match' else 2):
        file=('jacoby' if jacoby else mode)+str(limit)+'.xz'
        exact=Replay(Path('certs',file),limit if mode=='money' else 0,
                     limit if mode=='match' else 0,bool(jacoby))
        for key,table in exact.table.items():
            a,b,u,c,o=key
            k=a,b,(u if mode=='match' else jacoby),c,o
            checked.add(k)
            data=Path(folder,'v'+str(mapping[k])).read_bytes()
            for (x,y),r in table.items():
                l,h=unpack_from('<qq',data,(26*x+y)*16)
                width=max(width,h-l)
                den=r.denominator*(c if mode=='money' else 1)
                if not l*den<=r.numerator*2**56<=h*den:
                    raise ValueError(('disjoint',k,x,y,l,h,float(r)))
                total+=1
    if set(mapping)!=checked:raise ValueError('incomplete comparison')
    if width>4096:raise ValueError(('imprecise',width))
    print(f'mode={mode} size={size} contexts={len(checked)} tables={tables} positions={total} maxWidth={width}/2^56 disjoint=0')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',nargs='+')
    for directory in ap.parse_args().directory:compare(directory)
