"""Cross-check all cube fields with the exact colexicographic singles table."""
import lzma
from pathlib import Path
from struct import Struct
from sys import byteorder
from query import encode
from verify import boards

if byteorder!='little':
    raise RuntimeError('little-endian host required')

def price(v):
    x=0
    for a in v:
        x=x*46656+a
    return x

def stream(path):
    with Path(path).open('rb') as f:
        while chunk:=f.read(96*4096):
            for a in Struct('<48H').iter_unpack(chunk):
                yield price(a[:24]), price(a[24:])

index=[encode(s,6) for s in boards(6)]
with lzma.open('certs/home6.xz') as file:
    raw=file.read()
factor=36**34
scale=36**71
owned=stream('build/vault6.owned.full')
center=stream('build/vault6.center.full')
def check(a,b):
    start=((index[a]-1)*923+index[b]-1)*96
    def target(j):
        pos=start+24*j
        return scale+2*int.from_bytes(raw[pos:pos+24],'little')*factor
    if next(owned)!=(target(1),target(3)) or next(center)!=(target(2),target(2)):
        raise ValueError((a,b))

for i in range(1,924):
    for j in range(i,924):
        check(i,j)
    for j in range(i+1,924):
        check(j,i)
if list(owned) or list(center):
    raise ValueError('extra rows')
print('compared 3,407,716 exact normalized prices, Jacoby agrees on all singles')
