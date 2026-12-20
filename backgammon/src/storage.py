"""Read square certificate matrices, with optional modular differences."""
from functools import lru_cache
import mmap
from pathlib import Path
import struct
import subprocess


class Reader:
    """Random access to a raw or seekable DSC1 matrix."""
    def __init__(self,path,size,word,fields,delta=None):
        self.n=size
        self.bits=word*8
        self.delta=None
        self.pipe=None
        self.data=None
        p=Path(path)
        if p.suffix=='.dsc':
            with p.open('rb') as f:
                if struct.unpack('<4sIII',f.read(16))!=(b'DSC1',size,word,fields):
                    raise ValueError('matrix header')
            helper=Path(__file__).resolve().parents[1]/'build/codec'
            self.pipe=subprocess.Popen([helper,'stream',str(p)],stdin=subprocess.PIPE,
                                       stdout=subprocess.PIPE,text=True)
        else:
            self.fmt=struct.Struct('<'+('h' if word==2 else 'i')*fields)
            if p.stat().st_size!=size*size*self.fmt.size:raise ValueError('matrix size')
            with p.open('rb') as f:
                self.data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)

        if delta is not None:self.delta=Reader(delta,size,word,fields)

    @lru_cache(65536)
    def get(self,a,b):
        if self.pipe:
            self.pipe.stdin.write(f'{a} {b}\n')
            self.pipe.stdin.flush()
            line=self.pipe.stdout.readline()
            if not line:raise ValueError("DSC1 decoder stopped")
            fields=tuple(map(int,line.split()))
        else:
            if not (0<=a<self.n and 0<=b<self.n):
                raise ValueError('out of range')
            fields=self.fmt.unpack_from(self.data,self.fmt.size*(b*self.n+a))
        if self.delta is None:return fields
        sign=1<<(self.bits-1)
        return tuple(((x+y+sign)%(2*sign))-sign
                     for x,y in zip(fields,self.delta.get(a,b),strict=True))

    def close(self):
        self.get.cache_clear()
        if self.delta:self.delta.close()
        if self.data is not None:self.data.close()
        if self.pipe:
            self.pipe.stdin.close()
            self.pipe.stdout.close()
            if self.pipe.wait():raise RuntimeError('decoder error')
