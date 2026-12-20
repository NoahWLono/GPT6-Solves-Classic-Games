"""Exact money-cube values and actions on any pair of six-point homes."""
import argparse
from fractions import Fraction as Q
import os
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory

from query import active,parse
from precise_query import SCALE,trace
from verify import boards,ROLLS
from rules import side,plays

RIGHTS=('theirs','ours','center','jacoby')
SWAP=(1,0,2,3)


def read(words):
    if len(words)!=24:
        raise ValueError('price length')
    value=0
    for w in words:
        if not 0<=w<46656:
            raise ValueError('limb')
        value=value*46656+w
    if value>4*SCALE:
        raise ValueError('price range')
    return Q(value,SCALE)-2


def extract(n,men,a,b,limit,inside):
    env=dict(os.environ)
    env.setdefault('OMP_NUM_THREADS','3')
    env.setdefault('OMP_WAIT_POLICY','PASSIVE')
    both={}
    with TemporaryDirectory(dir='build') as tmp:
        for mode in ('owned','center'):
            cmd=['build/vault',str(n),str(men),mode,str(Path(tmp)/'q'),
                 f'query={a},{b}',f'cap={limit}']
            if mode=='owned' and n==15 and inside:
                cmd.append('mask=certs/filter15.bin')
            output=check_output(cmd,env=env,text=True)
            data={}
            for line in output.splitlines():
                if not line.startswith('value '):
                    continue
                k,*digits=map(int,line.split()[1:])
                if k in data or len(digits)!=48:
                    raise ValueError('price record')
                data[k]=read(digits[:24]),read(digits[24:])
            if mode=='owned':
                both=data
            elif data.keys()!=both.keys():
                raise ValueError('different endpoints')
            else:
                both={k:both[k]+prices for k,prices in data.items()}
    return both


def chart(x,y,men=15,limit=14900,n=None,inside=True):
    """One trace per distinct endpoint. Dice conditional on having rolled."""
    x,y=tuple(sorted(x)),tuple(sorted(y))
    if n is None:n=max(len(x),len(y))
    if not x or not y or not max(len(x),len(y))<=n<=men<=15 or min(x+y)<1 or max(x+y)>6:
        raise ValueError('need two live six-point homes')
    rank={s:i for i,s in enumerate(boards(n))}
    vals=extract(n,men,rank[x],rank[y],limit,inside)
    if 0 in vals and vals[0]!=(Q(-2 if len(y)==men else -1),)*3+(Q(-1),):
        raise ValueError('terminal gammon award')
    used={-1}
    options={i:{} for i in range(4)}
    for roll in ROLLS:
        acts={}
        for tr,(dest,_) in plays((side(*x,n=men),side(*y,n=men)),roll):
            k=rank[active(dest)]
            used.add(k)
            acts.setdefault(k,tr)
        for r,t in enumerate(SWAP):
            options[r][roll]=sorted([(-vals[k][t],tr) for k,tr in acts.items()],reverse=True)
    if vals.keys()!=used:
        raise ValueError('C++ and reference endpoints disagree')
    raw=tuple(sum((1+(d!=e))*choices[d,e][0][0] for d,e in ROLLS)/36
              for choices in options.values())
    demand=min(Q(1),2*raw[0])
    if vals[-1]!=(raw[0],)+tuple(max(x,demand) for x in raw[1:]):
        raise ValueError('root Bellman identity')
    return vals[-1],raw,options


def decision(pre,raw,r):
    if r==0:return 'no legal offer','none'
    offer=min(Q(1),2*raw[0])
    if pre[r]!=max(offer,raw[r]):
        raise ValueError('value')
    return ('double' if offer>raw[r] else 'roll' if offer<raw[r] else 'roll or double',
            'take' if 2*raw[0]<1 else 'pass' if 2*raw[0]>1 else 'take or pass')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('x')
    parser.add_argument('y')
    parser.add_argument('--cube',choices=RIGHTS,default='center')
    parser.add_argument('--dice',nargs=2,type=int,choices=range(1,7))
    parser.add_argument('--original',type=int,default=15,help='total number of original men')
    parser.add_argument('--ram',type=int,default=14900,help='stripe payload limit in decimal MB')
    parser.add_argument('--after-take',action='store_true',help='show checker play after acceptance')
    args=parser.parse_args()
    r=RIGHTS.index(args.cube)
    if args.after_take and not r:parser.error('cannot offer on an opponent-owned cube')
    pre,raw,opts=chart(parse(args.x),parse(args.y),args.original,args.ram)
    action,reply=decision(pre,raw,r)
    print('exact equity per present stake',pre[r])
    print('roll',raw[r])
    print('pre-roll',action)
    if r:
        print('value after take',2*raw[0],'after pass 1')
        print('optimal reply',reply)
    print('checker values per present stake','after take' if args.after_take else 'without a new double')
    for (d,e),moves in opts[0 if args.after_take else r].items():
        if args.dice and sorted(args.dice)!=[d,e]:
            continue
        for value,tr in moves:
            optimal=value==moves[0][0]
            if optimal or args.dice:
                print(f'{d}-{e}','optimal' if optimal else 'inferior',
                      value*(2 if args.after_take else 1),trace(tr))
