"""Independent exact verifier using tuples of distances and unbounded integers."""
from fractions import Fraction
from itertools import combinations_with_replacement as multisets
import argparse
import lzma
import struct

ROLLS = list(multisets(range(1,7), 2))


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def boards(n, points=6):
    rows = [t for k in range(n+1) for t in multisets(range(1,points+1), k)]
    # Compare from the most distant point to the nearest.
    return sorted(rows, key=lambda t: (sum(t), t[::-1]))


def step(t, d):
    if not t:
        return {()}
    if t[-1] < d:
        return {t[:-1]}
    out = set()
    for i,p in enumerate(t):
        if p >= d:
            more = (p-d,) if p>d else ()
            out.add(tuple(sorted(t[:i]+t[i+1:]+more)))
    return out


def endpoints(rows):
    rank = dict(zip(rows,range(len(rows))))
    singles = [[tuple(rank[x] for x in step(t,d)) for t in rows] for d in range(1,7)]
    for i in range(1,len(rows)):
        edges = []
        for d,e in ROLLS:
            a,b = singles[d-1],singles[e-1]
            dst = {k for j in a[i] for k in b[j]}
            if d == e:
                for _ in range(2):
                    dst = {k for j in dst for k in a[j]}
            else:
                dst.update(k for j in b[i] for k in a[j])
            require(dst and max(dst)<i, (i,d,e))
            edges.append(sorted(dst))
        yield edges


def read_file(path):
    return (lzma.open if str(path).endswith('.xz') else open)(path, 'rt', encoding='ascii')


def verify(path, expected=None, write_graph=None):
    with read_file(path) as data:
        mode,n,count,exp = data.readline().split()
        n,count,exp = map(int,(n,count,exp))
        require(mode in ('win','time') and 1<=n<=15 and 0<=exp<=90, 'header')
        if expected:
            require((mode,n)==expected, 'unexpected coverage')
        rows = boards(n)
        require(count==len(rows), 'board count')
        scale = 36**exp
        values = { (0,0):0 }
        height = [0]
        width = 0

        def check(a,b,edges):
            raw = data.readline().split()
            require(len(raw)==24 and list(map(int,raw[:2]))==[a,b], ('index',a,b))
            v = int(raw[2],16)
            total = 0
            for (d,e),legal,best in zip(ROLLS,edges,map(int,raw[3:]), strict=True):
                require(best in legal, ('illegal',a,b,d,e,best))
                def child(c):
                    return values[(b,c) if b and c else (c,0)]
                k = child(best)
                require(all(k<=child(x) for x in legal), ('deviation',a,b,d,e))
                total += (1 if d==e else 2)*k
            require(36*v == 36*scale + (-total if b else total), ('value',a,b))
            values[a,b] = v

        if write_graph:
            graph_header(write_graph, rows)
        memory = [None]
        for i,edges in enumerate(endpoints(rows),1):
            width += sum(map(len,edges))
            height.append(1+max(height[c] for moves in edges for c in moves))
            if write_graph:
                for dest in edges:
                    write_graph.write(struct.pack('<'+'H'*(1+len(dest)),len(dest),*dest))
            if mode=='time':
                check(i,0,edges)
            else:
                memory.append(edges)
                for j in range(1,i):
                    check(i,j,edges)
                for j in range(1,i+1):
                    check(j,i,memory[j])
        require(not data.read().strip(), 'trailing data')
        last = (count-1,0 if mode=='time' else count-1)
        print(mode,n,'verified',len(values)-1,'states',width,'one-side edges',
              'height',max(height),'last',Fraction(values[last],scale))
        return values,scale


def graph_header(stream, rows):
    stream.write(b'DSix')
    stream.write(struct.pack('<I',len(rows)))
    stream.write(bytes(map(len,rows)))


def export(n,path):
    rows = boards(n)
    with open(path,'wb') as stream:
        graph_header(stream,rows)
        for edges in endpoints(rows):
            for dest in edges:
                stream.write(struct.pack('<'+'H'*(1+len(dest)),len(dest),*dest))


if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('mode',choices=['time','win'])
    ap.add_argument('n',type=int)
    ap.add_argument('cert')
    ap.add_argument('--graph',help='write independently generated successor sets')
    args = ap.parse_args()
    if args.graph:
        with open(args.graph,'wb') as stream:
            verify(args.cert,(args.mode,args.n),stream)
    else:
        verify(args.cert,(args.mode,args.n))
