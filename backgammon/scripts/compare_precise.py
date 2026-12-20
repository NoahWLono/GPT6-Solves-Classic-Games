"""Check the new sweep against every earlier exact six-left win probability."""
import hashlib
import lzma
from pathlib import Path
from struct import unpack_from

def read(b):
    r=0
    for z in b:r=r*36**6+z
    return r


def index(a,b,n):
    i=min(a,b)
    # There are (n−1)^2 − (n−i)^2 records strictly before i.
    return (n-1)**2-(n-i)**2+(b-a if a==i else n-i+a-i-1)


file=Path('build/precise6.full').read_bytes()
digests=Path('build/precise6.rows').read_bytes()
with lzma.open('certs/win6.txt.xz','rt') as f:
    head=f.readline().strip()
    if head!='win 6 924 26':raise ValueError('header')
    count=0
    n=924
    for i in range(1,n):
        start=index(i,i,n)*48
        raw=file[start:start+(2*(n-i)-1)*48]
        if hashlib.sha256(raw).digest()!=digests[32*(i-1):32*i]:raise ValueError('digest')
    shift=36**71
    adjust=36**45
    for line in f:
        a,b,x=line.split(maxsplit=3)[:3]
        at=48*index(int(a),int(b),n)
        v=read(unpack_from('<12I',file,at))
        if v!=shift+2*int(x,16)*adjust:raise ValueError((a,b,v,x))
        count+=1
    if count!=923**2 or len(file)!=48*count:raise ValueError('coverage')
    print('matched',count,'ordinary signed home values')
