"""Persist exact refinements as integer offsets from published lower endpoints."""
import lzma
import mmap
import struct
import sys
from pathlib import Path


def convert(raw,full,compact):
    data=[]
    d=36**80
    precision=36**10
    last=-1
    with open(raw,'rb') as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as m:
        with open(full) as src:
            for line in src:
                i,x=line.split()
                i=int(i)
                l,h=struct.unpack_from('<qq',m,i*16)
                v,err=divmod((int(x,16)-3*d)*2**56*precision,d)
                correction=v-l*precision
                if i<=last or err or not (0<=correction<=(h-l)*precision<2**63):
                    raise ValueError(f'cannot represent refinement on row {i}')
                data.append(f'{i} {correction}\n')
                last=i
    packed=lzma.compress(''.join(data).encode('ascii'),preset=6)
    Path(compact).write_bytes(packed)
    print('refinements',len(data),'bytes',len(packed))


if __name__=='__main__':
    convert(*sys.argv[1:])
