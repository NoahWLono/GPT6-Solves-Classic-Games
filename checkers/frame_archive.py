"""Prototype bounded random-access archive for an already audited CHIX file.

Requires zstandard. This does not alter certificates or the Lean checker.
"""
import argparse
from bisect import bisect_right
from functools import lru_cache
from pathlib import Path
import mmap
import random
import struct
import time

import zstandard

HEAD = struct.Struct("<4s8sIQ")
DESC = struct.Struct("<QQQ")
ROW = struct.Struct("<QI")


def pack(source, dest, block):
    if not 16 <= block <= 65536 or source.resolve() == dest.resolve():
        raise ValueError("invalid block or same input and output")
    compressor = zstandard.ZstdCompressor(level=3, write_checksum=True)
    partial = dest.with_name(dest.name+".part")
    with source.open("rb") as f, partial.open("xb") as out:
        header = f.read(12)
        if header[:4] != b"CHIX" or (source.stat().st_size-12) % ROW.size:
            raise ValueError("invalid CHIX input")
        count = (source.stat().st_size-12)//ROW.size
        blocks = (count+block-1)//block
        out.write(HEAD.pack(b"CKZF",header[4:],block,count))
        out.write(bytes(blocks*DESC.size))
        directory = []
        for _ in range(blocks):
            chunk = f.read(block*ROW.size)
            kfirst = ROW.unpack_from(chunk)[0]
            encoded = compressor.compress(chunk)
            directory.append((kfirst,out.tell(),len(encoded)))
            out.write(encoded)
        out.seek(HEAD.size)
        for row in directory:
            out.write(DESC.pack(*row))
    partial.replace(dest)


class Archive:
    def __init__(self, path):
        self.file = path.open("rb")
        self.data = mmap.mmap(self.file.fileno(),0,access=mmap.ACCESS_READ)
        magic,self.header,self.block,self.count = HEAD.unpack_from(self.data)
        if magic != b"CKZF" or not 16<=self.block<=65536 or not self.count:
            raise ValueError("invalid frame archive header")
        self.nblocks = (self.count+self.block-1)//self.block
        self.directory = [DESC.unpack_from(self.data,HEAD.size+i*DESC.size) for i in range(self.nblocks)]
        self.first = [x[0] for x in self.directory]
        end = HEAD.size+self.nblocks*DESC.size
        prev = 0
        for key,offset,width in self.directory:
            if not (key>prev and offset==end and width>0):
                raise ValueError("invalid frame directory")
            prev,end = key,offset+width
        if end != len(self.data):
            raise ValueError("wrong frame archive length")
        self.z = zstandard.ZstdDecompressor()

    @lru_cache(maxsize=32)
    def frame(self,i):
        k,off,n = self.directory[i]
        length = min(self.block,self.count-i*self.block)*ROW.size
        frame = self.data[off:off+n]
        if zstandard.frame_content_size(frame) != length:
            raise ValueError("declared decompressed frame length mismatch")
        raw = self.z.decompress(frame,max_output_size=length,allow_extra_data=False)
        if len(raw)!=length or ROW.unpack_from(raw)[0]!=k:
            raise ValueError("frame size or first key mismatch")
        return raw

    def lookup(self,key):
        i = bisect_right(self.first,key)-1
        if i<0:
            return None
        raw = self.frame(i)
        a,b = 0,len(raw)//ROW.size
        while a<b:
            m = (a+b)//2
            if ROW.unpack_from(raw,m*ROW.size)[0] < key:
                a = m+1
            else:
                b = m
        if a*ROW.size<len(raw):
            k,r = ROW.unpack_from(raw,a*ROW.size)
            if k==key:
                return r
        return None


def audit(source,dest):
    arc = Archive(dest)
    with source.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as raw:
        if raw[:12]!=b"CHIX"+arc.header or len(raw)!=12+arc.count*ROW.size:
            raise ValueError("inconsistent source and archive")
        for i in range(arc.nblocks):
            start = 12+i*arc.block*ROW.size
            frame = arc.frame(i)
            if frame!=raw[start:start+len(frame)]:
                raise ValueError(f"frame {i} changes an indexed key or rating")
        rng = random.Random(42)
        checks = [ROW.unpack_from(raw,12+ROW.size*rng.randrange(arc.count)) for _ in range(10000)]
        start = time.perf_counter()
        for key,tag in checks:
            if arc.lookup(key)!=tag:
                raise ValueError("random-access rating mismatch")
        if arc.lookup(0) is not None or arc.lookup(2**64-1) is not None:
            raise ValueError("out-of-domain key incorrectly found")
        elapsed = time.perf_counter()-start
    print(f"Round-tripped {arc.count:,} records; {dest.stat().st_size:,}/{source.stat().st_size:,} bytes; 10,000 lookups in {elapsed:.3f} s.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=("pack","audit"))
    parser.add_argument("source",type=Path)
    parser.add_argument("dest",type=Path)
    parser.add_argument("--block",default=4096,type=int)
    a = parser.parse_args()
    if a.action=="pack":
        pack(a.source,a.dest,a.block)
    else:
        audit(a.source,a.dest)
