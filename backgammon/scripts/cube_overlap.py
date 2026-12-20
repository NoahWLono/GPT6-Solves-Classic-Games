"""Compare the exact six-left values to all five full home certificates."""
from array import array
import argparse
from contextlib import closing
import lzma
from pathlib import Path
import sys
from time import perf_counter

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from verify import boards, endpoints, ROLLS, require
from storage import Reader
from query import encode

U=16383
M=2**30-1
D=36**37
N=924


def compare(directory,exact,delta):
    start=perf_counter()
    rows=boards(6)
    require(len(rows)==N,'wrong size')
    large={t:i for i,t in enumerate(boards(15))}
    cols=[large[t] for t in rows[1:]]
    ids=[encode(t,6)-1 for t in rows]
    require(sorted(ids[1:])==list(range(N-1)),'not a bijection')
    def read(path,w,f):
        out=[array('i',[0])*(N*N) for _ in range(f)]
        with closing(Reader(path,len(large),w,f)) as r:
            k=N
            for b in cols:
                k+=1
                for record in r.row(cols,b):
                    for field,value in enumerate(record):
                        out[field][k]=value
                    k+=1
            require(k==N*N,'bad shape')
        print('loaded',path,'pairs',len(cols)**2,'elapsed',round(perf_counter()-start,3),flush=True)
        return out
    base,=read(directory/'b15.dsc',4,1)
    theirs,ours=read(directory/'c15.dsc',2,2)
    center,=read(directory/'center15.dsc',2,1)
    diff,=read(delta,2,1)
    require(not any(diff),'Jacoby differs after both have borne off')
    for table in [theirs,ours,center]:
        for a in range(1,N):
            table[a]=-U  # only a single win remains
    with lzma.open(exact) as f:
        data=f.read()
    require(len(data)==96*(N-1)**2,'wrong race file size')
    edges=[None]+[[(1+(d!=e),[N*t for t in opts])
                    for (d,e),opts in zip(ROLLS,groups,strict=True)]
                   for groups in endpoints(rows)]
    def roll(b,options,other):
        total=0
        for w,dest in options:
            x=other[b+dest[0]]
            for j in range(1,len(dest)):
                y=other[b+dest[j]]
                if y<x:x=y
            total-=w*x
        return total//36
    max_width=[0]*4
    max_error=0
    tight=[0]*4
    for a in range(1,N):
        for b in range(1,N):
            i=b*N+a
            o=96*(ids[a]*(N-1)+ids[b])
            low=roll(b,edges[a],ours)
            double=min(U,2*low)
            intervals=((base[i]-33,base[i]+33,M),(low,theirs[i],U),
                       (max(roll(b,edges[a],center),double),center[i],U),
                       (max(roll(b,edges[a],theirs),double),ours[i],U))
            for r,(lo,hi,scale) in enumerate(intervals):
                x=(2*int.from_bytes(data[o:o+24],'little')-D)*scale
                if not lo*D<=x<=hi*D:
                    raise ValueError((rows[a],rows[b],r,lo,x,hi))
                tight[r]+=int(lo==hi)
                max_width[r]=max(max_width[r],hi-lo)
                if r==0:max_error=max(max_error,abs(x-base[i]*D))
                o+=24
    print('matched',len(cols)**2,'live pairs x 5 fields, including identically zero Jacoby differences')
    print('cubeless, theirs, center, ours widths in respective grid steps',max_width)
    print('zero widths',tight,'max cubeless abs error in grid steps',max_error,'/',D)
    print('seconds',round(perf_counter()-start,3))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--directory',type=Path,default=Path('build'))
    p.add_argument('--exact',default='certs/home6.xz')
    p.add_argument('--delta',default='certs/jacoby15.delta.dsc')
    args=p.parse_args()
    compare(args.directory,args.exact,args.delta)
