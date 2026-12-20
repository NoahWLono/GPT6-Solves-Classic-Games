"""Recover a candidate common denominator and the feedback numerators.

No projection, precision guess or reconstruction arithmetic is relied upon
by the independent checker. All files are little endian.
"""
import argparse
from functools import lru_cache
from math import lcm
from mmap import mmap,ACCESS_READ
from pathlib import Path
from struct import unpack,pack
import sys
import time

P=32749
BOUND=106552*3*127


@lru_cache(None)
def power(n):
    return P**n


def horner(ds):
    """Balanced base conversion, low digit first."""
    def block(lo,n):
        if n<=32:
            t=0
            for i in range(lo+n-1,lo-1,-1):t=t*P+ds[i]
            return t
        m=n//2
        return block(lo,m)+power(m)*block(lo+m,n-m)
    return block(0,len(ds))


def product(t,u):
    a,b,c,d=t
    x,y,z,w=u
    return a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w


def reduce_until(a,b,stop):
    """Euclidean transformation to first remainder of at most stop bits.

    Higher digits propose a block. The full integer remainders and all
    candidate denominators are tested before use.
    """
    t=(1,0,0,1)
    if b.bit_length()<=stop:return t
    n=a.bit_length()
    drop=2*stop-n-72
    if drop>96:
        t=reduce_until(a>>drop,b>>drop,stop-drop)
        x,y,z,w=t
        u,v=x*a+y*b,z*a+w*b
        if u>=v>=0 and v.bit_length()<=stop+1:
            if v.bit_length()>stop:
                q=u//v
                return z,w,x-q*z,y-q*w
            return t
    if n-stop<=256:
        x,y,z,w=1,0,0,1
        while b.bit_length()>stop:
            q,r=divmod(a,b)
            x,y,z,w=z,w,x-q*z,y-q*w
            a,b=b,r
        return x,y,z,w
    mid=(n+stop)//2
    x,y,z,w=reduce_until(a,b,mid)
    u,v=x*a+y*b,z*a+w*b
    if v.bit_length()<=stop:return x,y,z,w
    q,r=divmod(u,v)
    t=z,w,x-q*z,y-q*w
    return product(reduce_until(v,r,stop),t)


def candidate(r,mod,bound=BOUND,slack=48):
    """r = a/d mod m, |a| <= bound*d. r/m is close to k/d."""
    stop=(mod.bit_length()+bound.bit_length()+1)//2
    _,_,z,w=reduce_until(mod,r,stop)
    d=abs(w)
    a=abs(z*mod+w*r)
    if not d or (bound*d*d<<slack)>=mod or a>bound*d:
        return None
    return d


class Residues:
    def __init__(self,mod):
        self.mod=mod
        self.k=mod.bit_length()
        self.inv=(1<<(2*self.k))//mod

    def center(self,x):
        """Signed residue with multiplication by a fixed reciprocal."""
        k=self.k
        if x<0 or x.bit_length()>2*k:raise ValueError('range')
        v=x-(((x>>(k-1))*self.inv)>>(k+1))*self.mod
        if v>3*self.mod:raise ArithmeticError('bad reciprocal')
        while 2*v>self.mod:v-=self.mod
        return v


class Stream:
    def __init__(self,base,limit):
        if sys.byteorder!='little':raise RuntimeError('little endian host required')
        name=Path(base)
        self.used=unpack('<I',name.with_suffix('.ckpt').read_bytes()[8:12])[0]
        if limit:
            if limit>self.used:raise ValueError('requested digits beyond checkpoint')
            self.used=limit
        with name.with_suffix('.dgs').open('rb') as f:
            self.mm=mmap(f.fileno(),0,access=ACCESS_READ)
        p,n,q,k=unpack('<4I',self.mm[:16])
        if (p,n,k)!=(P,106552,3) or not 1<=q<=8000:raise ValueError('header')
        self.offset=16+4*q
        self.q=q
        self.width=q+k
        self.core=self.mm[16:self.offset]
        if self.offset+2*self.width*self.used>len(self.mm):raise ValueError('short input')
        self.digits=memoryview(self.mm)[self.offset:].cast('H')

    def column(self,i,count):
        return horner(self.digits[i:count*self.width:self.width].tolist())

    def recover(self):
        start=time.monotonic()
        print('core',self.q,'digits',self.used,flush=True)
        mod=power(self.used)
        den=1
        for j in range(self.q,self.width):
            r=self.column(j,self.used)
            d=candidate(r,mod)
            if d is None:
                print('need more precision')
                return None
            den=lcm(den,d)
            print('projection',j-self.q,'bits',d.bit_length(),'lcm',den.bit_length(),
                  'time',round(time.monotonic()-start,3),flush=True)
        if den*den*BOUND*2>=mod:raise ValueError('unstable denominator')
        return den

    def write(self,den,out):
        start=time.monotonic()
        step=den.bit_length()//15+1
        while power(step)<=6*den:step+=1
        if step>self.used:raise ValueError('not enough digits')
        mod=Residues(power(step))
        length=(den.bit_length()+10)//8
        tmp=Path(str(out)+'.tmp')
        with tmp.open('wb') as f:
            f.write(pack('<4sII',b'DS2A',self.q,length))
            f.write(den.to_bytes(length,'little'))
            f.write(self.core)
            for i in range(self.q):
                x=mod.center(self.column(i,step)*den)
                if abs(x)>3*den:raise ArithmeticError(('denominator incomplete',i))
                f.write(x.to_bytes(length,'little',signed=True))
                if (i+1)%256==0 or i+1==self.q:
                    print('rows',i+1,'of',self.q,'seconds',round(time.monotonic()-start,2),flush=True)
        tmp.replace(out)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('base',help='digit file prefix without .dgs')
    ap.add_argument('--digits',type=int)
    ap.add_argument('--out',type=Path)
    ap.add_argument('--multiple',type=int,default=1)
    args=ap.parse_args()
    stream=Stream(args.base,args.digits)
    den=stream.recover()
    if den is None:raise SystemExit(2)
    if args.multiple<1:raise ValueError('positive multiplier required')
    print('common denominator bits',(den*args.multiple).bit_length())
    if args.out:stream.write(den*args.multiple,args.out)
