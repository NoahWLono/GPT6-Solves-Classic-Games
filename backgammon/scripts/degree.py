"""Check the exact degree of the certified one-checker rate by reduction."""
from itertools import product
from math import gcd,isqrt
from pathlib import Path
import sys


def divides(p,g,mod):
    # Coefficients in ascending order, g monic. Long division in F_mod.
    a=p[:]
    for i in range(len(a)-len(g),-1,-1):
        z=a[i+len(g)-1]
        for j,b in enumerate(g):
            a[i+j]=(a[i+j]-z*b)%mod
    return not any(a)


def verify(path,mod=59):
    if mod<2 or any(not mod%k for k in range(2,isqrt(mod)+1)):
        raise ValueError('not prime')
    coefficients=list(map(int,Path(path).read_text().split()))
    p=[v%mod for v in coefficients]
    if len(p)!=7 or p[-1]==0 or gcd(*coefficients)!=1:
        raise ValueError('expected a primitive sextic retaining full degree')
    count=0
    for d in range(1,4):
        for lower in product(range(mod),repeat=d):
            g=list(lower)+[1]
            if divides(p,g,mod):
                raise ValueError(('nontrivial divisor',g))
            count+=1
    print('prime',mod,'coefficients',p,'monic divisors excluded',count)
    print('irreducible sextic over the rationals by reduction')


if __name__=='__main__':
    verify(sys.argv[1])
