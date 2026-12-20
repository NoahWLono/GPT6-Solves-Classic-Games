"""Fresh wide endpoint scans followed by exact sparse comparison proofs."""
from factor_test import run
from pathlib import Path
from tempfile import TemporaryDirectory
import struct

def prove(root, n, late):
    s=str(root/'trial')
    flags=s+'.flags'
    points=root/'points'
    cmd=['build/right_proof',n,s,flags]
    options=['late'] if late else []
    run('build/factor_rights',n,s,312,'wide','pair',*options,threads=2)
    scan=run('build/check_rights',n,s,'wide','flags='+flags,*options,threads=2)
    for line in scan.splitlines():
        if line.startswith('right='):
            print(line)
    print(run(*cmd,'make',points,*options),end='')
    p=run(*cmd,'verify',points,*options)
    if 'unsettled=0' not in p:
        raise ValueError('incomplete')
    lines=points.read_text().splitlines()
    if lines:
        def bad(lines,msg):
            points.write_text(''.join(t+'\n' for t in lines))
            run(*cmd,'verify',points,*options,bad=msg)
        k,v=lines[0].split()
        bad([k+' '+str(int(v)-1 if int(v) else 1)],'point derivation')
        bad([lines[0]]*2,'repeated point')
        bad(['0 0'],'proof key')
        bad([k+' '+str(2**200)],'delta digit')
        points.write_text('\n'.join(lines)+'\n')
    if n==2:
        path=Path(flags+'.0')
        src=path.read_bytes()
        path.write_bytes(src+src[:8])
        run(*cmd,'verify',points,*options,bad='flag order')
        path.write_bytes(src+b'!')
        run(*cmd,'verify',points,*options,bad='flag record')
        path.write_bytes(struct.pack('<II',0,1))
        run(*cmd,'verify',points,*options,bad='flag record')
    print('n',n,'late',late,'replay and negative checks passed',flush=True)

if __name__=='__main__':
    with TemporaryDirectory(dir='build') as root:
        for n in (1,2):
            for late in (False,True):
                prove(Path(root),n,late)
