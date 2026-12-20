"""Compare filtered and full caches, exercising both color orientations."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory


def digest(path):
    with open(path, 'rb') as f:
        h = sha256()
        for chunk in iter(lambda: f.read(2**20), b''):
            h.update(chunk)
        return h.hexdigest()


def test(ref, other, n, count, late, folder):
    a = Path(folder)/'a'
    b = Path(folder)/'b'
    for binary, base, workers in [(ref,a,1),(other,b,2)]:
        opts = [str(binary),str(n),str(base),str(count),'pair','wide']
        if late:
            opts.append('late')
        subprocess.run(opts, env=dict(os.environ,OMP_NUM_THREADS=str(workers),
                       OMP_WAIT_POLICY='PASSIVE'), check=True)
    for end in ['prev','last']:
        u = digest(a.with_suffix('.'+end))
        v = digest(b.with_suffix('.'+end))
        if u != v:
            raise ValueError((n,late,end,u,v))
        print('matches',n,late,end,v,flush=True)


if __name__ == '__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('ref')
    cli.add_argument('other')
    cli.add_argument('--n', type=int, default=3, choices=(1,2,3))
    args=cli.parse_args()
    with TemporaryDirectory(dir='build') as d:
        for n in range(1,args.n+1):
            for late in (False,True):
                test(args.ref,args.other,n,{1:14,2:9,3:3}[n],late,d)
