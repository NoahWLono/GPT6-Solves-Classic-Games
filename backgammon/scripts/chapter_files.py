"""Store small score certificates as independent XZ blocks, or record digests only."""
import argparse
from hashlib import sha256
import lzma
from pathlib import Path
from shutil import copyfile,copyfileobj


def files(plan):
    count=int(plan.read_text().splitlines()[0].split()[-1])
    return ['plan']+[f'v{i}' for i in range(1,count+1)]


def digest(path):
    h=sha256()
    with path.open('rb') as f:
        for x in iter(lambda:f.read(1024*1024),b''):h.update(x)
    return h.hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('command',choices=['pack','unpack','manifest','check'])
    ap.add_argument('folder',type=Path)
    ap.add_argument('archive',type=Path)
    a=ap.parse_args()
    raw=a.folder
    arc=a.archive
    if a.command in ('manifest','pack'):
        arc.mkdir(parents=True,exist_ok=True)
        copyfile(raw/'plan',arc/'plan')
    if a.command=='unpack':
        raw.mkdir(parents=True,exist_ok=True)
        copyfile(arc/'plan',raw/'plan')
    names=files(arc/'plan')
    if a.command in ('pack','unpack'):
        if (arc/'plan').read_text().split()[1]=='3':raise ValueError('use manifest for large runs')
        # Only for N <= 2. Max uncompressed size 31,539,456 bytes per block.
        for i in range(1,len(names),16):
            path=arc/f'part{i//16:02d}.xz'
            chunk=names[i:i+16]
            if a.command=='pack':
                with lzma.open(path,'wb',preset=3) as f:
                    for key in chunk:
                        with (raw/key).open('rb') as src:copyfileobj(src,f)
            else:
                n=int((arc/'plan').read_text().split()[1])
                width=16*{1:26,2:351}[n]**2
                with lzma.open(path,'rb') as f:
                    for key in chunk:
                        data=f.read(width)
                        if len(data)!=width:raise ValueError('short archive')
                        (raw/key).write_bytes(data)
                    if f.read(1):raise ValueError('extra bytes')
    manifest=''.join(f'{digest(raw/name)}  {name}\n' for name in names)
    if a.command in ('manifest','pack'):(arc/'SHA256SUMS').write_text(manifest)
    elif (arc/'SHA256SUMS').read_text()!=manifest:raise ValueError('digest mismatch')
    print(a.command,a.folder,a.archive,len(names)-1,'tables')


if __name__=='__main__':main()
