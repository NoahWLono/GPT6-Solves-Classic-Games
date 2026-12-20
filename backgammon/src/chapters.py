"""Compile a finite match or bounded money game to a list of distinct score layers.

A positive award references an earlier opening in the same player's signs.
Negative codes -k denote a win worth k units. Code zero denotes a tied fresh
opening. Indices refer to one orientation, with an explicit opponent link.
"""
import argparse
from itertools import product
from pathlib import Path


def other(key):
    a,b,u,c,o=key
    return b,a,u,c,-o


def compile_plan(n,mode,limit):
    match=mode=='match'
    if n not in (1,2,3) or mode not in ('match','money','late') or limit<=0:
        raise ValueError('unsupported parameters')
    if limit>2**30 or (not match and limit&(limit-1)):
        raise ValueError('check range and use a power of two for money')
    context={}
    sharing={}
    steps=[]

    def produce(k):
        if k in context:
            return context[k]
        def equation(key):
            a,b,u,c,o=key
            def award(g):
                if not match:
                    return -1 if mode=='late' or (u and c==1) else -g
                left=a-g*c
                if left<=0:return -1
                if left==b:return 0
                return produce((left,b,int(u or min(a,b)==1),1,0))
            enabled=(c<a and (u or min(a,b)>1)) if match else c<limit
            price=produce((a,b,u,2*c,-1)) if o>=0 and enabled else 0
            return (award(1),award(2),award(3),price)

        r=other(k)
        left,right=equation(k),equation(r)
        pair=left,right
        if pair not in sharing:
            i=len(steps)+1
            j=i+(left!=right)
            steps.append((i,j,*left))
            if i!=j:steps.append((j,i,*right))
            sharing[pair]=i
            sharing[right,left]=j
        context[k],context[r]=sharing[pair],sharing[right,left]
        return context[k]

    if match:
        scores=range(1,limit+1)
        for a,b in sorted(product(scores,repeat=2),key=lambda x:sum(x)):
            produce((a,b,0,1,0))
            if min(a,b)==1:produce((a,b,1,1,0))
    else:
        for jacoby in (0,1):produce((0,0,jacoby,1,0))
    lines=[f'DSCH1 {n} {mode} {limit} {len(context)} {len(steps)}']
    lines.extend(' '.join(map(str,k+(t,))) for k,t in sorted(context.items()))
    lines.extend(' '.join(map(str,t)) for t in steps)
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int)
    ap.add_argument('mode',choices=['money','late','match'])
    ap.add_argument('limit',type=int)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    program=compile_plan(args.n,args.mode,args.limit)
    print(program.splitlines()[0])
    args.output.parent.mkdir(exist_ok=True,parents=True)
    args.output.write_text(program)
