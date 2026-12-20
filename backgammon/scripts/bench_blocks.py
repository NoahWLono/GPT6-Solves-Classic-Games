"""Compare synchronous, empty-turn-eliminated, and named pip-order sweeps."""
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import os
import subprocess


def execute(*cmd):
    print('+', *cmd, flush=True)
    subprocess.run(cmd, env={**os.environ, 'OMP_NUM_THREADS':'1'}, check=True)


def sha(path):
    digest = sha256()
    with path.open('rb') as f:
        while chunk := f.read(1048576):
            digest.update(chunk)
    print(digest.hexdigest(),path, path.stat().st_size, flush=True)
    return digest.digest()


def bench(n, late, modes):
    pop = 'late' if late else 'live'
    for method in modes:
        path = Path(f'build/pass-{pop}{n}-{method}.raw')
        points = path.with_suffix('.txt')
        seed = path.with_suffix('.raw.seed')
        extra = ('late',) if late else ()
        def sweep(length, *options):
            execute('python3','scripts/measure.py','build/block_sweep',str(n),str(path),
                    method,str(length),*extra,*options)
        sweep(480)
        gold = sha(path)
        execute('build/cube_lift',str(n),str(path),str(points))
        execute('build/check_fine',str(n),str(path),str(points),*(('single',) if late else ()))
        sha(points)
        if method=='rank':
            checkpoint = sha(seed)
            sweep(5)
            sweep(475,'resume')
            if sha(path)!=gold or sha(seed)!=checkpoint:
                raise ArithmeticError("resumed solve disagrees with original")
            print('resumed prices and checkpoint agree at convergence', flush=True)


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--men', type=int, nargs='+', default=[1,2], choices=(1,2,3))
    p.add_argument('--method', nargs='+', default=['plain','block','rank'],
                   choices=('plain','block','rank'))
    p.add_argument('--scoring', choices=('both','live','late'), default='both')
    args = p.parse_args()
    for n in args.men:
        for variant in ('live','late'):
            if args.scoring in ('both', variant):
                bench(n,variant=='late',args.method)
