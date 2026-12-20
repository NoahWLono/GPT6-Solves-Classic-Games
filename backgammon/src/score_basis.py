"""Normalized one-away opening boundaries for three- and four-away searches.

Only the proposal code reads the plain text output. The verifier uses
integer interval products in the same scale, at higher precision.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
import lzma

from check_post_family import plan, coefficients, dot, check
from check_mini import dest, dice
from check_second import prices


def weights(root):
    a, _, q = map(int, json.loads(lzma.decompress(
        (root/'post1.rate.xz').read_bytes()))['bracket'])
    r = Q(a, q)
    first, P, h = prices(root,38)
    cfg = plan(root/'postfamily')
    check(first <= len(cfg['prefix'])+1 and first == 33, 'wrong base cutoff')
    C = [Q(1)]
    for n, name in enumerate([*cfg['prefix'][:first-1],cfg['tail']],1):
        den,v = coefficients(root/'postfamily'/name)
        w = [0]*5
        for i,j in dice:
            if i==j: continue
            s, = dest(24,24,i,j)
            row = v[0,int(i>j),s]
            for k,t in enumerate(row):
                w[k] += t
        d = [Q(a,30*den) for a in w]
        C.append(dot(d,[P[max(0,n-j)] for j in range(1,7)]))
    return r,P[:first],C[:first],h,d[:4]+[Q(0),d[4]]


def scaled(q,unit):
    return (q.numerator*unit)//q.denominator


def propose(output,count,root,four=False):
    r,P,C,h,d = weights(root)
    unit = 2**80
    if four:
        from third_query import Index
        prior=Index(root)
        check(prior.r==r and count<=prior.last,'three-away prefix')
    init = scaled(r*(1-C[4 if four else 3]),unit)
    H,W = ([scaled(q*r**j,unit) for j,q in enumerate(z,1)] for z in (h,d))
    past = []
    with output.open('w') as f:
        print(count,init,file=f)
        print(*(scaled(r**j,unit) for j in range(25)),file=f)
        for n in range(count+1):
            if n < len(P):
                p,c = scaled(P[n]*r**n,unit),scaled(C[n]*r**n,unit)
            else:
                p,c = (sum(w*past[-j] for j,w in enumerate(A,1))//unit for A in (H,W))
            past.append(p)
            if four:
                print(p,c,scaled(prior.value(2,n,False),unit),file=f)
            else:
                print(p,c,file=f)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('count',type=int)
    ap.add_argument('output',type=Path)
    ap.add_argument('--root',type=Path,default=Path('certs'))
    ap.add_argument('--four',action='store_true')
    a=ap.parse_args()
    propose(a.output,a.count,a.root,a.four)
