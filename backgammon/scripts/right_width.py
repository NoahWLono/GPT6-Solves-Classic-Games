"""Check two live-cube grids before allocating the move replay cache."""
import argparse

import numpy as np

from right_inclusion import read


def widths(base, wide=False, limit=None):
    meta = set()
    kind = 8 if wide else 4
    lo, scale, cutoff = read(base,'last',kind,meta)
    hi, q, old = read(base,'prev',kind,meta)
    if len(meta)!=1 or q!=scale or old+1!=cutoff:
        raise ValueError('incompatible grids')
    block = len(lo)//2
    for right in range(2):
        peak = 0
        total = 0
        ties = 0
        end = (right+1)*block
        for start in range(right*block,end,2**19):
            stop = min(start+2**19,end)
            lower = lo[start:stop]
            upper = hi[start:stop]
            if lower.min()<1 or upper.max()>6*scale+1 or np.any(lower>upper):
                raise ValueError('crossed or out of range')
            delta = upper-lower
            peak = max(peak,int(delta.max()))
            total += int(np.sum(delta,dtype=np.uint64)) if peak<2**40 else sum(map(int,delta))
            ties += int(np.count_nonzero(delta==0))
        print('cutoff',cutoff,'right',right,'count',block,'scale',scale,
              'max',peak,'total',total,'zero',ties,flush=True)
        if limit is not None and peak>limit:
            raise ValueError('width exceeds requested limit')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base')
    parser.add_argument('--wide',action='store_true')
    parser.add_argument('--limit',type=int)
    args = parser.parse_args()
    widths(args.base,args.wide,args.limit)
