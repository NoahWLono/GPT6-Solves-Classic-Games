"""Prove late strict three- and four-away switches before decimal rounding."""
import argparse
from pathlib import Path
from fractions import Fraction as Q
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from third_query import Index,policy
from check_mini import check,dest


def audit(index):
    s=(24,24)
    for a,b in [(6,3),(5,2),(4,2),(5,2)]:
        s, = dest(*s,a,b)
    check(s==(9,10),'opening path')
    last=max(index.plan)
    check(index.plan[last]==[7427],'unexpected final transition')
    # Directed fixed-scale comparisons in units of r^-n, using the
    # published scalar intervals rather than any search data.
    def values(n,p,pos):
        lines,rows=policy(index,n,0,p,pos)
        def price(j,upper):
            if j>0:return index.r**j*index.value(2,n-j,upper)
            if index.m==4:
                if j==-1:return index.prior.value(2,n,upper)
                j+=1
            return index.value(0 if j==-1 else 1,n,upper)
        def bound(row,upper):
            labels,nums,d=row
            return sum(x*price(j,upper) for x,j in zip(nums,labels,strict=True))/d
        before,roll,drop,take=rows.values()
        def better(a,b):
            return bound(a,False)-bound(b,True)
        ans=' '.join(lines)
        print(n,'leader' if p else 'trailer',pos,ans,
              'scaled roll, pass and take',*(float(bound(v,False)) for v in (roll,drop,take)))
        return better,roll,drop,take,ans
    for n in (last-1,last):
        delta,a,b,c,text=values(n,0,s)
        check(delta(c,b)>0 and text.endswith('pass if offered'),'wrong reply')
        gap=delta(a,b) if n<last else delta(b,a)
        check(gap>0 and text.startswith('roll' if n<last else 'double'),'no strict switch')
        print('winning margin in trillionths of r^-n',int(gap*10**12))
    if index.m==4:
        for n in (37843,37844):
            delta,a,b,c,text=values(n,1,(9,11))
            if n==37843:
                check('pass' in text and delta(b,c)>0,'trailer pass')
            else:
                check('take' in text and delta(c,b)>0,'trailer take')
        print('strict transitions confirmed')
        return
    for n in (30087,30088):
        delta,a,b,c,text=values(n,1,(4,17))
        if n==30087:
            check('double' in text and min(delta(a,b),delta(a,c))>0,'leader double')
        else:
            check('roll' in text and max(delta(b,a),delta(c,a))>0,'leader roll')
    for n in (45960,45961):
        delta,a,b,c,text=values(n,1,(4,22))
        if n==45960:
            check('pass' in text and delta(b,c)>0,'trailer pass')
        else:
            check('take' in text and delta(c,b)>0,'trailer take')
    print('strict transitions confirmed')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('root',type=Path,nargs='?',default=Path('certs'))
    ap.add_argument('--four',action='store_true')
    args=ap.parse_args()
    audit(Index(args.root,4 if args.four else 3))
