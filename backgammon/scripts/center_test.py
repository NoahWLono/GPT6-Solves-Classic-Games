"""Test centered play, coarse to wide restart and independent proof replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import struct

from factor_test import run
from right_policy import Rights,UNIT
from contextlib import closing


def trial(root,late):
    n=2
    a=str(root/'a')
    b=a+'w'
    opt=['late'] if late else []
    run('build/factor_rights',n,a,132,'pair',*opt)
    run('build/factor_rights',n,b,180,'wide','pair','from='+a+'.last',*opt,threads=2)
    run('build/check_rights',n,b,'wide','flags='+b+'.flags',*opt)
    run('build/right_proof',n,b,b+'.flags','make',b+'.points',*opt)
    run('build/right_proof',n,b,b+'.flags','verify',b+'.points',*opt)
    for jac in (False,True):
        c=str(root/('j' if jac else 'c'))
        d=c+'w'
        mode=opt+(['jacoby'] if jac else [])
        run('build/factor_center',n,a,c,132,'pair',*mode)
        run('build/check_rights',n,c,'owner='+a,*mode)
        run('build/factor_center',n,b,d,180,'wide','pair','from='+c+'.last',*mode,threads=2)
        run('build/factor_center',n,b,d+'.tmp',165,'wide','from='+c+'.last',*mode)
        run('build/factor_center',n,b,d+'.tmp',15,'wide','pair','from='+d+'.tmp.last',*mode)
        for end in ('.last','.prev'):
            if Path(d+end).read_bytes()!=Path(d+'.tmp'+end).read_bytes():
                raise ValueError('restart disagreement')
        scan=['build/check_rights',n,d,'wide','owner='+b]
        flags=d+'.flags'
        report=run(*scan,'flags='+flags,*mode,threads=2)
        for line in report.splitlines():
            if line.startswith('right='):
                print(line)
        proof=['build/right_proof',n,b,flags]
        mark=d+'.points'
        run(*proof,'make',mark,'center='+d,*mode)
        replay=run(*proof,'verify',mark,'center='+d,*mode)
        if 'unsettled=0' not in replay:
            raise ValueError('partial certificate')
        with closing(Rights(b,d)) as db:
            for r in (0,1,db.center):
                for x,y in (((6,),(1,)),((25,25),(2,18)),((1,),(23,23)),
                            ((23,24),(23,24)),((1,1),(5,5)),((7,12),(7,11))):
                    action,(lo,hi),roll,offer=db.decision(r,x,y)
                    lower,upper=offer[2] if action=='double' else roll
                    if not lo<=lower<=upper<=hi:
                        raise ValueError('policy price mismatch')
                    if (x,y)==((6,),(1,)) and r and offer[1]!=(UNIT,UNIT):
                        raise ValueError('exact tie')
                    if (x,y)==((1,),(23,23)):
                        if lo!=UNIT*(1 if late or r==3 else 3):
                            raise ValueError('terminal child scoring')
        wrong=opt+([] if jac else ['jacoby'])
        run(*scan,*wrong,bad='center header')
        run('build/factor_center',n,b,d,1,'wide','from='+d+'.last',*wrong,bad='center header')
        path=Path(d+'.last')
        good=path.read_bytes()
        value=struct.unpack_from('<Q',good,64)[0]
        path.write_bytes(good[:64]+struct.pack('<Q',value-1)+good[72:])
        run(*scan,*mode,bad='replay mismatch')
        path.write_bytes(good)
    eq=Path(str(root/'cw.last')).read_bytes()[64:]==Path(str(root/'jw.last')).read_bytes()[64:]
    if late!=eq:
        raise ValueError('wrong effect of Jacoby')
    print('late',late,'restart, scoring and proof checks passed',flush=True)


if __name__=='__main__':
    with TemporaryDirectory(dir='build') as root:
        for late in (False,True):
            trial(Path(root),late)
