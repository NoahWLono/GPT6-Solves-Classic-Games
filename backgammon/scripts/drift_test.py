"""Independent drift replay and malformed certificates on both populations."""
from factor_test import run
from pathlib import Path
from tempfile import TemporaryDirectory
import struct

def exercise(root, n, late):
    opts=['late'] if late else []
    base=str(root/'money')
    path=root/'weights'
    step=60 if n==1 else 132
    run('build/factor_rights',n,base,step,'pair',*opts,threads=2)
    interval=run('build/check_rights',n,base,*opts)
    if interval.count('barrierErrors=0')!=2:
        raise ValueError('barriers')
    def generate(threads):
        run('build/factor_drift',n,base+'.last',path,256,*opts,threads=threads)
        return path.read_bytes()
    raw=generate(1)
    if generate(2)!=raw:
        raise ValueError('thread dependence')
    print('n',n,'late',late,run('build/check_drift',n,base,path,*opts,threads=2).splitlines()[-1])
    def reject(msg):
        run('build/check_drift',n,base,path,*opts,bad=msg)
    path.write_bytes(raw[:-1])
    reject('truncated input')
    path.write_bytes(raw+b'!')
    reject('length')
    path.write_bytes(raw[:64]+bytes(2)+raw[66:])
    reject('weight range')
    # In-range weights, with a consistent peak, but too small in the interior.
    path.write_bytes(raw[:56]+struct.pack('<Q',1)+struct.pack('<H',1)*((len(raw)-64)//2))
    reject('drift failure')
    path.write_bytes(raw)
    run('build/factor_drift',n,base+'.prev',path,256,*opts,bad='even lower')
    run('build/factor_drift',n,base+'.last',path,1,*opts,bad='budget')
    run('build/check_drift',n,base,path,*([] if late else ['late']),bad='lower header')
    print('two thread counts and negative checks passed',flush=True)

if __name__=='__main__':
    with TemporaryDirectory(dir='build') as root:
        for n in (1,2):
            for late in (False,True):
                exercise(Path(root),n,late)
