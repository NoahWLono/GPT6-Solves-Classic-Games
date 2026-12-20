"""Pack or unpack precise money charts and their two verification witnesses."""
import argparse
import hashlib
import lzma
from pathlib import Path
import subprocess

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def run(mode,variant,n):
    m=(0,26,351,3276)[n]
    name=f'{variant}{n}'
    weights='weight' if variant=='live' else 'lweight'
    ext='raw' if mode=='pack' else 'audit'
    out=Path('build')
    certs=Path('certs')
    base=out/f'{name}.{ext}'
    fine=out/f'fine-{name}.{ext}'
    sums=certs/f'fine-{name}.sha256'
    points=out/f'cube-{name}.txt'
    target=out/f'shield-{name}.{ext}'
    diff=certs/f'guard-{name}.xz'
    offsets=certs/f'points-{name}.xz'
    names=[certs/f'fine-{name}.{i:02}.xz'
           for i in range((m*m+2**19-1)//2**19)]
    original=(out/f'{weights}{n}.{ext}').read_bytes()
    if len(original)!=4*m*m:raise ValueError('weight size')
    def xor(delta):
        if len(original)!=len(delta):raise ValueError('delta size')
        return (int.from_bytes(original,'little') ^ int.from_bytes(delta,'little')).to_bytes(len(original),'little')
    cmd=['build/finepack',mode,str(n),str(base)]
    if mode=='pack':
        with subprocess.Popen([*cmd,str(fine)],stdout=subprocess.PIPE) as p:
            for dest in names:
                data=p.stdout.read(24*2**19)
                if not data:raise ValueError('truncated encoder')
                dest.write_bytes(lzma.compress(data,preset=3))
            if p.stdout.read(1) or p.wait():raise ValueError('encoder failed')
        offsets.write_bytes(lzma.compress(points.read_bytes(),preset=4))
        diff.write_bytes(lzma.compress(xor(target.read_bytes()),preset=3))
        sums.write_text(''.join(f'{digest(f)}  {f}\n' for f in (fine,target,points)))
        print(name,'sizes (value offsets, points, weight differences)',
              sum(p.stat().st_size for p in names),offsets.stat().st_size,diff.stat().st_size)
    else:
        tmp=fine.with_suffix('.tmp')
        with tmp.open('wb') as outdata, subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=outdata) as p:
            for source in names:
                p.stdin.write(lzma.decompress(source.read_bytes()))
            p.stdin.close()
            if p.wait():raise ValueError('decoder failed')
        data=xor(lzma.decompress(diff.read_bytes()))
        point=lzma.decompress(offsets.read_bytes())
        actual=[digest(tmp),hashlib.sha256(data).hexdigest(),hashlib.sha256(point).hexdigest()]
        if actual!=[s.split()[0] for s in sums.read_text().splitlines()]:
            raise ValueError('digest mismatch')
        tmp.replace(fine)
        target.write_bytes(data)
        points.with_suffix('.audit').write_bytes(point)
        print(name,'decoded and verified three raw digests')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['pack','unpack'])
    p.add_argument('variant',choices=['live','late'])
    p.add_argument('n',type=int,choices=[1,2,3])
    a=p.parse_args()
    run(a.mode,a.variant,a.n)
