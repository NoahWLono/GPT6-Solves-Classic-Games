"""Compare overlapping domains using exact integer cross-products.
Requires the standard 3-left, 4-left and full-home raw matrices.
Optional --contact includes both 3-original and 3-left contact tables.
"""
import argparse
from itertools import combinations_with_replacement as multi
from math import comb
from struct import unpack_from
from mmap import mmap, ACCESS_READ
from pathlib import Path
from query import encode
from verify import require,boards


def raw(path):
    with Path(path).open('rb') as f:
        return mmap(f.fileno(),0,access=ACCESS_READ)


def overlap(path3,path4,home,single=None,hyper=None):
    three,four,matrix=map(raw,(path3,path4,home))
    mid={x:i for i,x in enumerate(boards(15))}
    # Enumerate three-left rows independently in colex order and identify
    # their four-left ranks by insertion of a zero.
    sides=sorted(multi(range(24),3),key=lambda x:x[::-1])
    rank4=[encode(x,4) for x in sides]
    offsets=[0]
    for x in sorted(multi(range(24),4),key=lambda x:x[::-1])[1:]:
        offsets.append(offsets[-1]+comb(28-x[-1],4)-1)
    require(len(three)==587926*96 and len(four)==128*offsets[-1],'race lengths')
    n3=0
    scale3=36**37
    scale4=36**49
    ratio=36**12
    if single:
        win=raw(single)
        score=raw(hyper)
    for i,x in enumerate(sides[1:],1):
        start=offsets[rank4[i]-1]
        for j in range(1,comb(27-x[-1],3)):
            a=96*n3
            b=128*(start+rank4[j]-1)
            n3+=1
            for k in range(4):
                u=int.from_bytes(three[a+24*k:a+24*k+24],'little')
                v=int.from_bytes(four[b+32*k:b+32*k+32],'little')
                require(u*ratio==v,(i,j,k))
                if not k and single:
                    lo,hi=unpack_from('<qq',win,16*(3276*i+j))
                    require(lo*scale3 <= (2*u-scale3)*(2**56) <= hi*scale3,(i,j,'single'))
    require(n3==587926,'overlap count')
    print(f'race 3 and 4 agree on {n3} rows, {4*n3} exact fields')
    if single:
        print(f'3-left contact contains the exact single-win race equities on {n3} pairs')
    small=boards(4)[1:]
    for x in small:
        start=offsets[encode(x,4)-1]
        for y in small:
            pos=128*(start+encode(y,4)-1)
            s=int.from_bytes(four[pos:pos+32],'little')
            w,=unpack_from('<i',matrix,4*(mid[y]*54264+mid[x]))
            require((w-33)*scale4 <= (2*s-scale4)*(2**30-1) <= (w+33)*scale4, (x,y))
    print(f'home 15 contains all {len(small)**2} exact 4-left home race equities')
    if not single:
        return
    n=0
    for i,x in enumerate(sorted(multi(range(26),2),key=lambda x:x[::-1])):
        if not i:continue
        for j,y in enumerate(sorted(multi(range(26),2),key=lambda x:x[::-1])):
            if not j or any(0<p<25 and 25-p in y for p in x):continue
            pos=16*(3276*encode(x,3)+encode(y,3))
            lo,hi=unpack_from('<qq',win,pos)
            l,h=unpack_from('<qq',score,pos)
            require(max(lo,l)<=min(hi,h),(x,y))
            n+=1
    require(n==106552,'contact comparison count')
    print(f'single and scoring contact bounds intersect on all {n} pairs with both sides off')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--contact',action='store_true')
    args=ap.parse_args()
    overlap('build/races.audit','build/race4.bin','build/b15.bin',
            *(['build/single3.audit','build/contact3.audit'] if args.contact else []))
