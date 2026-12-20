"""Compare optimized cone queries, full dumps and prior databases."""
from pathlib import Path
from random import Random
from subprocess import run,PIPE,DEVNULL
from tempfile import TemporaryDirectory
from race_query import Race
from sweep_query import solve,before
from counts import race


def check(x,y,old,n,dump=None):
    v,rolled,chart=solve(x,y,n)
    if dump and solve(x,y,n,dump)!=(v,rolled,chart):
        raise ArithmeticError(('dump',x,y))
    if v!=old.row(x,y):raise ArithmeticError(('old',x,y))
    for (r,dice),(price,ts) in chart.items():
        vals=old.choices(x,y,dice,r)
        if price!=max(vals.values()) or set(ts)!={s for s,p in vals.items() if p==price}:
            raise ArithmeticError(('policy',x,y,r,dice))


for n in range(1,7):
    if before(n,10**9)!=race(n):raise ArithmeticError('cardinality')
with TemporaryDirectory(dir='build') as td:
    p=Path(td)/'test'
    run(['build/race_sweep','3',p,'dump'],check=True,stdout=DEVNULL)
    rows=p.with_suffix('.rows')
    proof=rows.read_bytes()
    if proof!=Path('certs/sweep3.rows').read_bytes():raise ArithmeticError('stage commitments')
    old=Race('certs/races.xz')
    rng=Random(161)
    cases=[((1,),(4,)),((5,),(5,)),((2,3,7),(1,2,17)),((1,23),(1,1,1))]
    for _ in range(12):
        z=rng.randrange(1,24)
        def toss(k):
            return tuple(sorted(rng.randrange(1,k+1) for _ in range(rng.randrange(1,4))))
        cases.append((toss(z),toss(24-z)))
    for a,b in cases:check(a,b,old,3,p.with_suffix('.full'))
    old.close()
    for blob,reason in [(proof[:16],b'proof truncated'),(bytes([proof[0]^1])+proof[1:],b'value mismatch'),
                        (proof+b'x',b'trailing proof')]:
        rows.write_bytes(blob)
        f=run(['build/check_race_sweep','3',rows],stdout=DEVNULL,stderr=PIPE)
        if not f.returncode or reason not in f.stderr:raise RuntimeError((reason,f.stderr))
    print(len(cases),'three-left cones match all policies and values, three proof failures detected')
old=Race('certs/home6.xz',6)
for x,y in [((1,)*6,(6,)),((2,3,4,4,5,6),(1,2,4,5)),((1,2,3,4,5,6),(2,)*6)]:
    check(x,y,old,6)
old.close()
print('three six-left cones match every policy and value')
