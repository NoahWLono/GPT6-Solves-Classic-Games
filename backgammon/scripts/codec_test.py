"""Bit-exact regression tests for Raw, DSC1, deltas and damaged containers."""
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from storage import Reader


def run(*args,ok=True):
    p=subprocess.run(['build/codec',*map(str,args)],capture_output=True)
    if (p.returncode==0)!=ok:
        raise ValueError((args,p.returncode,p.stderr))
    return p.stdout


def test():
    rng=random.Random(2651)
    with tempfile.TemporaryDirectory(dir='build') as temp:
        root=Path(temp)
        for n,word,num in [(1,2,1),(67,2,2),(121,4,2),(2053,2,1),(129,4,1)]:
            data=root/str(n)
            other=root/(str(n)+'-variant')
            base=data.with_suffix('.dsc')
            delta=other.with_suffix('.dsc')
            a=rng.randbytes(n*n*word*num)
            b=bytearray(a)
            for i in range(0,len(a),97):
                b[i:i+3]=rng.randbytes(min(3,len(a)-i))
            data.write_bytes(a)
            other.write_bytes(b)
            run('pack',n,word,num,data,base)
            run('pack',n,word,num,data,base,ok=False)
            run('delta-pack',base,other,delta)
            if run('unpack',base)!=a or run('delta-unpack',base,delta)!=b:
                raise ValueError('round trip')
            fmt=struct.Struct('<'+('h' if word==2 else 'i')*num)
            x=Reader(base,n,word,num,delta)
            y=Reader(data,n,word,num)
            z=Reader(base,n,word,num)
            try:
                cols=[rng.randrange(n) for _ in range(143)]
                if list(y.row(cols,n-1))!=list(z.row(cols,n-1)):
                    raise ValueError('batched access')
                for col,row in [(0,0),(n-1,n-1)]+[(rng.randrange(n),rng.randrange(n)) for _ in range(200)]:
                    j=(row*n+col)*fmt.size
                    if x.get(col,row)!=fmt.unpack_from(b,j) or y.get(col,row)!=fmt.unpack_from(a,j):
                        raise ValueError('random access')
            finally:
                x.close()
                y.close()
                z.close()
            run('get',base,n,n-1,ok=False)
            with base.open('r+b') as f:
                f.truncate(base.stat().st_size-1)
            run('unpack',base,ok=False)
    print('DSC1 passed plain, modular delta, random access, partial tile and malformed index tests')


if __name__=='__main__':
    test()
