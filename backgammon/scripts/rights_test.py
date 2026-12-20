"""Compare both cube rights to independent prefix scans at both precisions."""
from pathlib import Path
from tempfile import TemporaryDirectory
from factor_test import run
import struct

SOLVE='build/factor_rights'
CHECK='build/check_rights'

def require(b,why):
    if not b:
        raise ValueError(why)

def cases(folder,late):
    n=2
    a=str(folder/'a')
    b=str(folder/'b')
    old=str(folder/'old')
    opt=['late'] if late else []
    for extra in [[],['wide']]:
        opts=opt+extra
        # Match the prior one-field solver byte for byte after its header.
        run(SOLVE,n,a,9,'pair','plain',*opts)
        run(CHECK,n,a,'plain','step',*opts)
        if extra:
            run('build/factor_wide',n,old,9,*opt)
            for end in ['.last','.prev']:
                require(Path(a+end).read_bytes()[64:]==Path(old+end).read_bytes()[64:],'plain')
        # Both parities use a different resident layout.
        for k in [9,10]:
            run(SOLVE,n,a,k,'pair','every=6',*opts)
            report=run(CHECK,n,a,'step',*opts,threads=2)
            require(report.count('updateErrors=0')==2,'independent update')
            run(SOLVE,n,b,3,'pair','from='+a+'.prev',*opts,threads=2)
            run(SOLVE,n,a,k+2,'pair',*opts)
            for end in ['.last','.prev']:
                require(Path(a+end).read_bytes()==Path(b+end).read_bytes(),'restart')
        # Previously checked fully factored one-field paths above.
        print('late',late,'wide',bool(extra),'plain and 2 rights, both parities, threads, restart OK')
    run(SOLVE,n,a,132,'pair',*opt,threads=2)
    print('\n'.join(x for x in run(CHECK,n,a,*opt).splitlines() if x.startswith('right=')))
    # Check the scale conversion by constructing the equivalent wide grid
    # explicitly, including the sign-independent +1 bias.
    buf=Path(a+'.last').read_bytes()
    h=list(struct.unpack_from('<8Q',buf))
    shift=(1<<56)//h[4]
    h[4]=1<<56
    lifted=folder/'lifted'
    with lifted.open('wb') as f:
        f.write(struct.pack('<8Q',*h))
        for z, in struct.iter_unpack('<I',buf[64:]):
            f.write(struct.pack('<Q',1+(z-1)*shift))
    run(SOLVE,n,b,1,'wide','from='+str(lifted),*opt)
    run(SOLVE,n,b+'x',1,'wide','from='+a+'.last',*opt,threads=2)
    require(Path(b+'.last').read_bytes()==Path(b+'x.last').read_bytes(),'scale lift')
    run(SOLVE,n,b,184,'pair','wide','from='+a+'.last',*opt,threads=2)
    print('\n'.join(x for x in run(CHECK,n,b,'wide',*opt).splitlines() if x.startswith('right=')))
    table=Path(b+'.last')
    raw=table.read_bytes()
    table.write_bytes(raw+b'!')
    run(CHECK,n,b,'wide',*opt,bad='length')
    run(SOLVE,n,b+'x',1,'wide','from='+str(table),*opt,bad='surplus data')
    table.write_bytes(raw[:64]+bytes(8)+raw[72:])
    run(CHECK,n,b,'wide',*opt,bad='value range')
    run(SOLVE,n,b+'x',1,'wide','from='+str(table),*opt,bad='grid range')
    # A wrong in-range price in a valid slot must fail the directed step.
    for r in range(2):
        idx=64+8*106552*r
        value=struct.unpack_from('<Q',raw,idx)[0]
        bad=raw[:idx]+struct.pack('<Q',value-1)+raw[idx+8:]
        table.write_bytes(bad)
        run(CHECK,n,b,'wide',*opt,'step','right='+str(r),bad='replay mismatch')
    table.write_bytes(raw)
    run(CHECK,n,b,'wide',*([] if late else ['late']),bad='header')
    print('late',late,'scale lift, both barriers and negative checks passed',flush=True)


if __name__=='__main__':
    with TemporaryDirectory(dir='build') as root:
        for late in (False,True):
            cases(Path(root),late)
