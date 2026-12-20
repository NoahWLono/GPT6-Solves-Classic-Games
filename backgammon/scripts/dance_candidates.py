"""Suggest symmetrical cube-cycle witnesses with an optional external GNU oracle.

All outputs here are heuristics for directing a search. No evaluations
are used as rigorous lower or upper bounds in the independent analysis.
"""
import argparse
from itertools import combinations_with_replacement
from pathlib import Path
import re
import subprocess
import tempfile
from compare_gnu import position


def search(through=9,bar=False):
    for d in range(1,7):
        yield d,()
        options=[i for i in range(1,through+1) if i!=d]
        if bar:
            options.append(25)
        for k in (1,2,3):
            for extra in combinations_with_replacement(options,k):
                if all(25-i not in extra for i in extra):
                    yield d,extra


def sides(d,extra,inside=False):
    fixed=[p for p in range(1,7) if p!=d for _ in range(2)]
    return sorted(fixed+[25,25-d if inside else d]+list(extra))


def engine(batch,args):
    lines=['new session','set player 0 human','set player 1 human','set turn 1','set display off',
           'set jacoby off','set beavers 0','set cube value 2',
           f'set evaluation chequerplay evaluation plies {args.depth}']
    if args.depth:
        lines.append(f'set evaluation movefilter {args.depth} 0 2 5 0.16')
        if args.depth > 2:
            lines.append(f'set evaluation movefilter {args.depth} 2 2 0 0.04')
    for d,extra in batch:
        s=sides(d,extra,args.inside)
        lines.append('set board '+position(s,s))
        for e in range(1,7):
            lines.extend([f'set dice {d} {e}','set cube owner 0','hint 1','set cube owner 1','hint 1'])
    lines.append('quit')
    with tempfile.NamedTemporaryFile('w') as f:
        f.write('\n'.join(lines)+'\n');f.flush()
        data=Path(args.data)
        cmd=[args.gnu,'-r','-t','-q','-D',str(data.parent),'-P',str(data),
             '-s',args.settings,'-c',f.name]
        text=subprocess.check_output(cmd,stderr=subprocess.STDOUT,text=True)
    used=list(map(int,re.findall(r'Cubeful (\d+)-ply.*Eq\.:',text)))
    eq=[float(x) for x in re.findall(r'Eq\.:\s+([+-]?[0-9]+\.[0-9]+)',text)]
    if len(eq)!=len(batch)*12:
        raise ValueError(('cube record count',len(eq),len(batch),text[-200:]))
    if used != [args.depth]*len(eq):
        raise ValueError(('actual depths differ from request',used))
    for k,(d,extras) in enumerate(batch):
        m,t=(sum((2-(d==e))*eq[12*k+2*e-2+field] for e in range(1,7))/11 for field in range(2))
        yield d,extras,m,t


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--gnu',required=True)
    ap.add_argument('--settings',required=True)
    ap.add_argument('--data',required=True)
    ap.add_argument('--depth',type=int,default=0,choices=range(5))
    ap.add_argument('--inside',action='store_true',
                    help='replace each home blot by a man on the corresponding enemy point')
    ap.add_argument('--input',help='candidate list from a previous scan')
    ap.add_argument('--top',type=int)
    ap.add_argument('--through',type=int,default=9,choices=range(1,19),
                    help='largest additional point in the symmetric search')
    ap.add_argument('--bar',action='store_true',help='allow further men on the bar')
    args=ap.parse_args()
    pairs=list(search(args.through,args.bar))
    if args.input:
        pairs=[]
        for line in Path(args.input).read_text().splitlines():
            if not line or line.startswith('#'):continue
            d,x,*_=line.split()
            pairs.append((int(d),tuple(map(int,x.split(','))) if x!='-' else ()))
    pairs=pairs[:args.top]
    for d,x in pairs:
        s=sides(d,x,args.inside)
        if len(s)>15 or d not in range(1,7) or any(
                i not in range(1,26) or 25-i in s for i in s):
            raise ValueError('invalid symmetric position')
    family=' rear' if args.inside else ''
    print(f'# heuristic only. GNU {args.depth}-ply{family}. die extras mean_opponent mean_self 97m_minus_86t',flush=True)
    rows=[]
    for i in range(0,len(pairs),64):
        batch=pairs[i:i+64]
        rows.extend(engine(batch,args))
    for d,x,m,t in sorted(rows,key=lambda r:97*r[2]-86*r[3],reverse=True):
        print(d,','.join(map(str,x)) if x else '-',f'{m:.6f} {t:.6f} {97*m-86*t:.6f}')


if __name__=='__main__':main()
