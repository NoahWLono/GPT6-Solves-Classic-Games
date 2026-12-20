"""Split and reassemble feedback files, validating length and SHA-256."""
import argparse
from hashlib import sha256
from pathlib import Path

chunk=20*1024*1024
ap=argparse.ArgumentParser()
ap.add_argument('action',choices=['pack','unpack'])
ap.add_argument('mode',choices=['contact','single'])
args=ap.parse_args()
label='system2' if args.mode=='contact' else 'system-single2'
path=Path(f'build/points-{label}.bin')
digest=Path(f'certs/{label}.sha256')
def part(i):
    return Path(f'certs/{label}.{i:02}.dat')

h=sha256()
if args.action=='pack':
    with path.open('rb') as f:
        i=0
        while data:=f.read(chunk):
            h.update(data)
            part(i).write_bytes(data)
            i+=1
    if part(i).exists():raise ValueError('obsolete segment')
    digest.write_text(f'{h.hexdigest()}  {path}\n')
else:
    tmp=path.with_suffix('.tmp')
    with tmp.open('wb') as f:
        i=0
        while part(i).is_file():
            data=part(i).read_bytes()
            if not 0<len(data)<=chunk:raise ValueError('bad segment')
            f.write(data)
            h.update(data)
            i+=1
    if not i or h.hexdigest()!=digest.read_text().split()[0]:raise ValueError('bad checksum')
    tmp.replace(path)
print(label,path.stat().st_size,'bytes',i,'pieces',h.hexdigest())
