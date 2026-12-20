"""Lossless archive for exact four-left equities. Single-byte tags and
shortened base-36 numerators. No legal move rules are needed to decode.
"""
import argparse
import hashlib
import lzma
from pathlib import Path
import struct

POW=tuple(36**i for i in range(50))
S=POW[-1]
WIDTH=tuple((n.bit_length()+7)//8 for n in POW)
COUNT=10477351
BATCH=2**20
BASE=Path('certs/race4.sha256')


def literal(x):
    if not 0<=x<=S:
        raise ValueError('out of range')
    if not x or x==S:
        return bytes([x==S])
    a,b=0,49
    while a+1<b:
        m=(a+b)//2
        if x%POW[m]:b=m
        else:a=m
    return bytes([54-a])+(x//POW[a]).to_bytes(WIDTH[49-a],'little')


def encode(row):
    w,l,c,h=[int.from_bytes(v,'little') for v in row]
    offer=min(S,2*l-S//2)
    out=literal(w)
    out+=b'\x02' if l==w else literal(l)
    out+=b'\x03' if c==offer else b'\x02' if c==w else literal(c)
    out+=b'\x03' if h==offer else b'\x04' if h==c else b'\x02' if h==w else literal(h)
    return out


def decode(data,count):
    pos=0
    out=bytearray()
    for i in range(count):
        values=[]
        for k in range(4):
            v=data[pos]
            pos+=1
            if v==0:x=0
            elif v==1:x=S
            elif v==2 and k>=1:x=values[0]
            elif v==3 and k>=2:x=min(S,2*values[1]-S//2)
            elif v==4 and k==3:x=values[2]
            elif 6<=v<=54:
                h=v-5
                n=WIDTH[h]
                x=int.from_bytes(data[pos:pos+n],'little')*POW[49-h]
                pos+=n
            else:raise ValueError((i,k,'invalid tag'))
            if not 0<=x<=S:raise ValueError((i,k,'value overflow'))
            values.append(x)
            out+=x.to_bytes(32,'little')
    if pos!=len(data):raise ValueError('part size')
    return out


def process(action,raw):
    digest=hashlib.sha256()
    if action=='pack':
        if raw.stat().st_size!=COUNT*128: raise ValueError('unexpected input length')
        f=raw.open('rb')
    else:
        tmp=raw.with_suffix(raw.suffix+'.temp')
        f=tmp.open('wb')
    with f:
        for i,first in enumerate(range(0,COUNT,BATCH)):
            name=Path(f'certs/race4.{i:02}.xz')
            count=min(BATCH,COUNT-first)
            if action=='pack':
                blob=f.read(128*count)
                payload=bytearray()
                for row in struct.iter_unpack('32s32s32s32s',blob):
                    payload.extend(encode(row))
                name.write_bytes(lzma.compress(payload,preset=2))
            else:
                blob=decode(lzma.decompress(name.read_bytes()),count)
                f.write(blob)
            digest.update(blob)
            print(name,count,name.stat().st_size,flush=True)
    if digest.hexdigest()!=BASE.read_text().split()[0]:
        raise ValueError('wrong raw digest')
    if action=='unpack':tmp.replace(raw)
    print(digest.hexdigest(),raw)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('action',choices=['pack','unpack'])
    ap.add_argument('raw',type=Path,default=Path('build/race4.bin'),nargs='?')
    args=ap.parse_args()
    process(args.action,args.raw)
