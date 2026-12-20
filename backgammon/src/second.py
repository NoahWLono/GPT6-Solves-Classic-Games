"""Candidate policies for an accepted leader offer at n-away versus two-away.

Money-equivalent stake is 2. One further redouble by the trailer is legal
when n>2. Only the candidate generation depends on the old policy index.
"""
from fractions import Fraction as Q
import json
import lzma
from math import lcm
from pathlib import Path
import sys

from post_family import save
from post_rate import Kernel,M,POWERS


def candidate(k,probe):
    base,_=k.basis(probe)
    # Unused Crawford rows are zero so the same wire format can be replayed.
    rows=[[(1-2*p)*base[j][c][p*M+i] for j in POWERS]
          for c in (1,2) for p in (0,1) for i in range(M)]
    d=lcm(*(x.denominator for row in rows for x in row))
    return [hex(d),[['0x0']*5]*(2*M)+[[hex(int(t*d)) for t in row] for row in rows]]


def run(folder,limit):
    folder.mkdir(parents=True,exist_ok=True)
    k=Kernel()
    ix=json.loads(lzma.decompress(Path('certs/post1.index.xz').read_bytes()))
    values=[Q(1)]+[Q(int(a,16),int(b,16)) for a,b in ix['prefix']]
    poly=list(map(int,Path('certs/post1.poly').read_text().split()))
    while len(values)<limit:
        values.append(sum(values[-j]*poly[j] for j in POWERS)/(-poly[0]))
    seen={}
    plan={'format':'second-v1','tables':[]}
    # For the larger scores evaluate a single proposed profile and let
    # the checker decide whether the policy comparisons remain valid.
    for n in range(2,limit+1):
        scale=1<<120
        v={j:Q(round(scale*values[max(0,n-2*j)]/values[n-2]),scale) for j in POWERS}
        key=tuple(v.items())
        if key not in seen:seen[key]=save(folder,candidate(k,v))
        name=seen[key]
        plan['tables'].append(name)
        print('score',n,name,flush=True)
        (folder/'plan.tmp').write_text(json.dumps(plan,indent=2)+'\n')
        (folder/'plan.tmp').replace(folder/'plan')


if __name__=='__main__':
    run(Path(sys.argv[1]),int(sys.argv[2]))
