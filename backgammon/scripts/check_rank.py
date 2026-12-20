"""Compare rankers and a separate inclusion-exclusion count."""
from random import Random
from subprocess import run
from counts import live,locked,no_last_turn
from rules import consistent
from static_rank import rank,unrank,count


def check(n,after):
    rng=Random(10249+n)
    top=count(n,after)
    if top!=live(n)-locked(n)-after*no_last_turn(n):
        raise ArithmeticError(n)
    if n<3:
        sample=range(top)
    else:
        sample=[0,top-1]+[rng.randrange(top) for _ in range(257)]
        if n==15 and not after:sample.extend([2**64-1,2**64,2**64+1])
    data=run(['build/static_rank',str(n)+('a' if after else '')],text=True,input=''.join(f'{j}\n' for j in sample),
             stdout=-1,check=True).stdout.splitlines()
    if data[0]!=f'{n} {top}':raise ArithmeticError('count')
    for i,line in zip(sample,data[1:],strict=True):
        w=list(map(int,line.split()))
        b=tuple(w[1:27]),tuple(w[27:])
        if w[0]!=i or not consistent(b,n) or b!=unrank(i,n,after) or rank(b,n,after)!=i:
            raise ArithmeticError((i,n,b))
    print('last-turn' if after else 'static',n,top,len(sample),'checked',flush=True)


if __name__=='__main__':
    for a in [False,True]:
        for m in range(1,16):check(m,a)
