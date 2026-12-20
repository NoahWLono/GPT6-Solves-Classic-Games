"""Pack/unpack bounded-size XZ streams. Raw files are recomputable scratch."""
import argparse
import lzma
import hashlib
from pathlib import Path

ap=argparse.ArgumentParser()
ap.add_argument("mode",choices=["pack","unpack"])
ap.add_argument("n",type=int,choices=(1,2,3))
ap.add_argument("--kind",choices=("contact","live","pair","wins","single","weight","late","lwins","lpair","lweight"),default="contact")
a=ap.parse_args()
stride={"contact":16,"live":32,"pair":16,"wins":4,"single":16,"weight":4,
        "late":32,"lwins":4,"lpair":16,"lweight":4}[a.kind]
size=[0,26,351,3276][a.n]**2*stride
raw=Path(f"build/{a.kind}{a.n}.raw")
digest=Path(f"certs/{a.kind}{a.n}.sha256")
parts=[Path(f"certs/{a.kind}{a.n}.{k:02}.xz") for k in range((size+2**25-1)//2**25)]
if a.mode=='pack':
    if raw.stat().st_size!=size:
        raise ValueError('wrong input size')
    with raw.open('rb') as f:
        for p in parts:
            p.write_bytes(lzma.compress(f.read(2**25),preset=3))
    digest.write_text(hashlib.sha256(raw.read_bytes()).hexdigest()+'  '+str(raw)+'\n')
else:
    dest=raw.with_suffix('.audit')
    tmp=dest.with_suffix('.tmpfile')
    with tmp.open('wb') as f:
        for p in parts:
            f.write(lzma.decompress(p.read_bytes()))
    if tmp.stat().st_size!=size or hashlib.sha256(tmp.read_bytes()).hexdigest()!=digest.read_text().split()[0]:
        raise ValueError('bad contact data')
    tmp.replace(dest)
