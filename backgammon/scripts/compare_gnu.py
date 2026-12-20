"""Optional, standalone GNUBG 1.08 two-sided table comparison.
This uses output of makebearoff. No GNU data is bundled or linked.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as multiset
import argparse
import base64
import hashlib
import lzma
import struct
import subprocess
import re
from pathlib import Path
from query import encode
from verify import ROLLS, boards, endpoints, require

N=924
S=36**37
T=65535


def position(x,y):
    bits=''.join('1'*z.count(p)+'0' for z in (y,x) for p in range(1,26))
    return base64.b64encode(int(bits[::-1],2).to_bytes(10,'little')).decode().strip('=')


def validate_dump(tool,path,ext,rows,g):
    for i in range(1,N):
        j=N-i
        code=position(rows[i],rows[j])
        out=subprocess.check_output([tool,'-p',code,path],text=True,stderr=subprocess.STDOUT)
        pair=re.search(r'Position +([0-9]+) +([0-9]+)',out)
        require(pair and tuple(map(int,pair.groups()))==(g[i],g[j]), ('rank',code))
        fields=re.findall(r'(?:Cubeless equity|Owned cube|Centered cube|Opponent owns cube)\s*:\s*([+-]?[0-9]+[.][0-9]+)',out)
        vals=struct.unpack_from('<4H',ext,40+8*(g[i]*N+g[j]))
        require(len(fields)==4 and all(abs(float(a)-(2*b/T-1))<0.0000502
                 for a,b in zip(fields,vals)),('display',code,fields,vals))
    print('bearoffdump agreed on ranks and displayed fields for',N-1,'test pairs')


def compare(path,tool):
    ext=Path(path).read_bytes()
    require(ext[:16]==b'gnubg-TS-06-06-1' and len(ext)==40+8*N*N,'GNU TS header')
    print('external bytes',len(ext),'sha256',hashlib.sha256(ext).hexdigest())
    with lzma.open('certs/home6.xz') as f:
        exact=f.read()
    require(len(exact)==(N-1)**2*96,'DS size')
    rows=boards(6)
    rank=[encode(x,6) for x in rows]
    lex={x:i for i,x in enumerate(t for k in range(7) for t in multiset(range(1,7),k))}
    g=[lex[x] for x in rows]
    require(sorted(g)==sorted(rank)==list(range(N)),'rank coverage')
    order=(0,3,2,1)   # external row: cubeless, owned, centered, opponent-owned
    probs=[[0]*N for _ in rows]
    approx=[[0]*N for _ in rows]
    if tool:validate_dump(tool,path,ext,rows,g)
    worst=[(0,0,0)]*4
    resp=resp_strict=0
    for a in range(1,N):
        for b in range(1,N):
            vals=struct.unpack_from('<4H',ext,40+8*(g[a]*N+g[b]))
            pos=96*((rank[a]-1)*(N-1)+rank[b]-1)
            for k in range(4):
                v=int.from_bytes(exact[pos:pos+24],'little')
                w=vals[order[k]]
                # GNU stored values describe the no-offer alternative.
                # Apply the present offer before comparing pre-roll values.
                guess=2*w if k<2 else max(2*w,min(2*T,4*vals[3]-T))
                err=abs(2*v*T-guess*S)
                if err>worst[k][0]:worst[k]=(err,a,b)
                if not k:
                    probs[a][b]=v
                    approx[a][b]=w
                if k==1 and ((4*v<=3*S)!=(4*w<=3*T)):
                    resp+=1
                    resp_strict+=4*v!=3*S
                pos+=24
    print('live pairs', (N-1)**2,'fields',4*(N-1)**2)
    for k,(err,i,j) in enumerate(worst):
        print(('off','theirs','center','ours')[k],'max absolute signed error',
              float(Q(err,S*T)), 'at',rows[i],rows[j],position(rows[i],rows[j]))
    print('take/pass differences for take-on-tie rule',resp,'strict',resp_strict)
    with lzma.open('certs/win6.txt.xz','rt') as f:
        require(f.readline().split()==['win','6','924','26'],'win header')
        checked=0
        for line in f:
            i,j,x,_=line.split(' ',3)
            require(int(x,16)*36**11==probs[int(i)][int(j)],('win6',i,j))
            checked+=1
        require(checked==851929,'win6 coverage')
        print('win6 probabilities agree exactly',checked)

    graph=[None]+list(endpoints(rows))
    proxy=[[0]*N for _ in rows]
    reply=[[0]*N for _ in rows]
    weights=[1+(d!=e) for d,e in ROLLS]
    worst_play=(0,)
    worst_proxy=(0,0,0)
    worst_reply=(0,0,0)
    suboptimal=strict=0

    def pair(i,j):
        nonlocal worst_play,worst_proxy,worst_reply,suboptimal,strict
        eu=br=0
        # Fixed proxy plays the smallest table value, breaking ties by
        # ascending successor pips then reverse lexicographic checker tuple.
        # Exact adversary best responds to that same policy at every layer.
        predicted,true=approx[j],probs[j]
        all_reply,all_proxy=reply[j],proxy[j]
        for h,dests in enumerate(graph[i]):
            choice=dests[0]
            score=predicted[choice]
            opt=true[choice]
            best=all_proxy[choice]
            for z in dests[1:]:
                if predicted[z]<score:
                    score=predicted[z]
                    choice=z
                if true[z]<opt:opt=true[z]
                if all_proxy[z]<best:best=all_proxy[z]
            delta=true[choice]-opt
            if delta:
                suboptimal+=1
                conflict=all(predicted[z]>score for z in dests if true[z]==opt)
                strict+=conflict
                if conflict:
                    best_id=next(z for z in dests if true[z]==opt)
                    print('strict',position(rows[i],rows[j]),rows[i],rows[j],ROLLS[h],
                          'proxy',rows[choice],score,'optimum',rows[best_id],predicted[best_id],
                          'win loss',Q(delta,S))
                if delta>worst_play[0]:
                    better=next(z for z in dests if true[z]==opt)
                    worst_play=(delta,i,j,h,choice,better,conflict)
            eu+=weights[h]*all_reply[choice]
            br+=weights[h]*best
        require(eu%36==br%36==0,'inexact recurrence')
        x,y=S-eu//36,S-br//36
        proxy[i][j],reply[i][j]=x,y
        require(x<=probs[i][j]<=y,('policy ordering',i,j))
        if probs[i][j]-x>worst_proxy[0]:worst_proxy=(probs[i][j]-x,i,j)
        if y-probs[i][j]>worst_reply[0]:worst_reply=(y-probs[i][j],i,j)
    for i in range(1,N):
        for j in range(1,i):pair(i,j)
        for j in range(1,i+1):pair(j,i)
    print('unordered checker problems',(N-1)**2*21)
    print('suboptimal selected moves',suboptimal,'of which no table-minimizing move is optimal',strict)
    if suboptimal:
        d,i,j,h,choice,better,conflict=worst_play
        print('max one-roll win probability loss',Q(d,S),float(Q(d,S)),position(rows[i],rows[j]),
              rows[i],rows[j],ROLLS[h],'chosen',rows[choice],'optimal',rows[better],
              'strict conflict',conflict)
    for label,(loss,i,j) in [('proxy on roll',worst_proxy),('best response on roll',worst_reply)]:
        print(label,'worst win probability gap',Q(loss,S),float(Q(loss,S)),
              position(rows[i],rows[j]),rows[i],rows[j])


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('database',help='output file of makebearoff -t 6x6')
    ap.add_argument('--bearoffdump',help='optional command for on-disk format check')
    args=ap.parse_args()
    compare(args.database,args.bearoffdump)
