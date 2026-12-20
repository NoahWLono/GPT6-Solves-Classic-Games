"""Check strict best opening endpoints across both capped scoring conventions."""
from contextlib import closing
from fractions import Fraction
import csv
import sys
from score_query import Scores,S,ROLLS

def report(w,out):
    if w.mode!='money':
        raise ValueError('expected original-checker money chart')
    records=csv.writer(out,lineterminator='\n')
    records.writerow(['low','high','chosen_id','example_trace','unit',
                      'ordinary_lo','ordinary_hi','ordinary_min_margin',
                      'jacoby_lo','jacoby_hi','jacoby_min_margin'])
    rows=[]
    for d,e in ROLLS:
        if d==e:continue
        result=[]
        for variant in [0,1]:
            t=w.ids[(0,0,variant,1,0)]
            options=w.options(t,w.start,w.start,(d,e))
            i,trace,best=w.choice(t,w.start,w.start,(d,e))
            rival=max(v[0][1] for j,v in options.items() if j!=i)
            lead=best[0]-rival
            if lead<=0 or options[i][0]!=best:
                raise ArithmeticError((d,e,variant,'no strict separation'))
            result.append((i,trace,*best,lead))
        if result[0][0]!=result[1][0]:
            raise ArithmeticError((d,e,'different endpoints'))
        i,trace=result[0][0:2]
        steps=' '.join(f'{x.source}/{x.target}' for x in trace)
        rows.append([d,e,i,steps,S,*result[0][2:],*result[1][2:]])
    records.writerows(rows)
    if len(rows)!=15:
        raise ArithmeticError('wrong class count')
    for d,e,_,_,_,l,u,_,a,b,_ in rows:
        if not (u<a<=b<0 if (d,e)==(1,2) else 0<a<=b<l):
            raise ArithmeticError((d,e,'expected Jacoby closer to zero'))
    for variant,a in [('ordinary',5),('Jacoby',8)]:
        gap=min(rows,key=lambda x:x[a+2])
        print(variant,'smallest proven advantage at',gap[:2],Fraction(gap[a+2],S),file=sys.stderr)
        print(variant,'winner',w.label((sum(x[a] for x in rows),sum(x[a+1] for x in rows)),15),file=sys.stderr)

if __name__=='__main__':
    with closing(Scores(sys.argv[1])) as w:
        report(w,sys.stdout)
