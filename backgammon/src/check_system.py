"""Exact reconstruction and independent optimality check for two checkers.

Only integer additions, small exact divisions and ordinal comparisons
are needed. No modular code, elimination routine or heuristic is imported.
"""
from array import array
from argparse import ArgumentParser
from collections import deque
from hashlib import sha256
from math import gcd
from pathlib import Path
from struct import unpack,iter_unpack
from subprocess import run
import sys
import time

M=351**2
N=106552
DICE=[(a,b) for a in range(1,7) for b in range(a,7)]
DOUBLES=[i for i,(a,b) in enumerate(DICE) if a==b]
OTHERS=[i for i,(a,b) in enumerate(DICE) if a!=b]


def require(p,reason):
    if not p:raise ValueError(reason)


def read_core(file):
    values=[None]*M
    with Path(file).open('rb') as f:
        magic,q,width=unpack('<4sII',f.read(12))
        require(magic==b'DS2A' and 1<=q<=N and 1<=width<=100000,'header')
        require(Path(file).stat().st_size==12+4*q+(q+1)*width,'certificate size')
        den=int.from_bytes(f.read(width),'little')
        require(den and width==(den.bit_length()+10)//8,'denominator')
        ids=list(unpack(f'<{q}I',f.read(q*4)))
        require(ids==sorted(set(ids)) and 3<=ids[0] and ids[-1]<M,'core IDs')
        for i in ids:
            v=int.from_bytes(f.read(width),'little',signed=True)
            require(abs(v)<=3*den,('large value',i))
            values[i]=v
    return den,ids,values


def read_policy(path):
    raw=Path(path).read_bytes()
    require(len(raw)==N*88,'policy size')
    policy=[None]*M
    last=2
    for i,*row in iter_unpack('<22I',raw):
        require(last<i<M and max(row)<M,('policy format',i))
        policy[i]=row
        last=i
    return policy


def work_order(policy,core):
    """Compute a triangularization afresh, ignoring any purported order."""
    known=set(core)|{0,1,2}
    children=[None]*M
    count=[0]*M
    queue=deque()
    todo=0
    for i,row in enumerate(policy):
        if row is None:continue
        todo+=1
        if i in known:continue
        for j in set(row)-known:
            count[i]+=1
            if children[j] is None:children[j]=[]
            children[j].append(i)
        if not count[i]:queue.append(i)
    order=[]
    while queue:
        j=queue.popleft()
        order.append(j)
        for i in children[j] or ():
            count[i]-=1
            if not count[i]:queue.append(i)
    require(all(policy[i] for i in core),'absent core ID')
    require(len(order)+len(core)==todo,'cycle or missing child')
    return order+core


def expand(den,core,v,policy,single):
    v[:3]=[-den]*3 if single else [-den,-2*den,-3*den]
    limit=den if single else 3*den
    order=work_order(policy,core)
    for i in order:
        row=policy[i]
        total=sum(v[row[k]] for k in DOUBLES)+2*sum(v[row[k]] for k in OTHERS)
        num,r=divmod(-total,36)
        require(not r,('nonintegral',i))
        require(abs(num)<=limit,('payoff range',i))
        if v[i] is not None:require(v[i]==num,('core equation',i))
        v[i]=num
    return v


def audit_rank(values,policy,checker):
    # The C++ checker only sees the order, since all valid entries have
    # the same positive denominator. Zero denotes a missing board.
    by_value=sorted((i for i,v in enumerate(values) if v is not None),key=values.__getitem__)
    ranks=array('I',[0])*M
    require(sys.byteorder=='little' and ranks.itemsize==4,'architecture')
    rank=0
    previous=None
    for i in by_value:
        if values[i]!=previous:
            rank+=1
            previous=values[i]
        ranks[i]=rank
    run([str(checker),str(policy)],input=ranks.tobytes(),check=True)
    return rank


def compare(values,den,table):
    raw=Path(table).read_bytes()
    require(len(raw)==16*M,'comparison table')
    for i,(lo,hi) in enumerate(iter_unpack('<qq',raw)):
        if values[i] is None:continue
        require(lo*den<=values[i]<<56<=hi*den,('interval',i))


def rank(a,b):
    require(0<=a<=b<=25 and b!=0,'side')
    return b*(b+1)//2+a


def identify(r):
    def side(i):
        for b in range(26):
            a=i-b*(b+1)//2
            if 0<=a<=b:return a,b
        raise ValueError('bad side')
    if r<3:return f'terminal class {r+1}'
    return side(r//351),side(r%351)


def display(label,num,den,path=None):
    g=gcd(num,den)
    a,b=num//g,den//g
    hx=f'{a:#x}/{b:#x}\n'.encode()
    print(label,'~',num/den,'bits',a.bit_length(),b.bit_length(),
          'fraction sha256',sha256(hx).hexdigest(),flush=True)
    if path:Path(path).write_bytes(hx)


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('file')
    ap.add_argument('policy')
    ap.add_argument('--checker',default='build/check_order')
    ap.add_argument('--single',action='store_true')
    ap.add_argument('--compare')
    ap.add_argument('--query',type=int,nargs=4,metavar=('X','Y','U','V'))
    ap.add_argument('--dice',type=int,nargs=2)
    ap.add_argument('--export',help='exact signed hexadecimal fraction for the requested value')
    args=ap.parse_args()
    t=time.monotonic()
    den,core,values=read_core(args.file)
    print('denominator bits',den.bit_length(),'feedback',len(core),'single',args.single,flush=True)
    policy=read_policy(args.policy)
    expand(den,core,values,policy,args.single)
    print('integer equations',N,'seconds',round(time.monotonic()-t,3),flush=True)
    distinct=audit_rank(values,args.policy,args.checker)
    print('distinct values including terminals',distinct,'seconds',round(time.monotonic()-t,3),flush=True)
    if args.compare:
        compare(values,den,args.compare)
        print('verified interval enclosure for',N,'boards and 3 terminals',flush=True)
    i=rank(23,24)*352
    num=-sum(values[policy[i][k]] for k in OTHERS)
    label='23,24 conditioned on non-doubles' if args.single else '23,24 conditional opener'
    display(label,num,15*den,args.export if not args.query else None)
    if args.query:
        a,b,c,d=args.query
        i=rank(a,b)*351+rank(c,d)
        require(policy[i],'invalid overlap')
        display('pre-roll',values[i],den,args.export if not args.dice else None)
        if args.dice:
            roll=tuple(sorted(args.dice))
            j=policy[i][DICE.index(roll)]
            print('next (opponent first)',identify(j))
            display('after dice',-values[j],den,args.export)
    elif args.dice:ap.error('supply --query with --dice')
    print('verified in',round(time.monotonic()-t,3),'seconds')


if __name__=='__main__':main()
