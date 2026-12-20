"""Cross-test the exact cube sweep on games with and without gammon awards."""
import ctypes as ct
from fractions import Fraction as Q
import os
from pathlib import Path
import resource
import subprocess
import struct
from tempfile import TemporaryDirectory

from verify import boards, export, ROLLS
from query import active
from rules import side,plays

resource.setrlimit(resource.RLIMIT_CORE,(0,0))
env=dict(os.environ,OMP_NUM_THREADS='2',OMP_WAIT_POLICY='PASSIVE')


def run(*cmd, fail=None):
    x=subprocess.run(cmd,capture_output=True,text=True,env=env)
    if fail:
        if not x.returncode or fail not in x.stderr:
            raise RuntimeError((cmd,x.returncode,fail,x.stderr))
    elif x.returncode:
        raise RuntimeError((cmd,x.returncode,x.stderr))
    return x.stdout


def frame(path,bits):
    block=bytearray((len(bits)+7)//8)
    for i,b in enumerate(bits):
        block[i>>3]|=b<<(i&7)
    dst=ct.create_string_buffer(2*len(block)+1024)
    lib=ct.CDLL('libzstd.so.1')
    z=lib.ZSTD_compress(dst,len(dst),bytes(block),len(block),1)
    if not 0<z<=len(dst):
        raise ValueError('zstd')
    path.write_bytes(struct.pack('<I',z)+dst.raw[:z])


def value(words):
    v=0
    for w in words:
        v=v*46656+w
    return Q(v,36**71)-2


def rows(path):
    return [(value(z[:24]),value(z[24:])) for z in
            struct.iter_unpack('<48H',path.read_bytes())]


def proof(n):
    """Python Fraction Bellman rows from the full maximum-priority generator."""
    sides=boards(n)
    ids={s:i for i,s in enumerate(sides)}
    edges=[[]]
    for s in sides[1:]:
        turns=[]
        for roll in ROLLS:
            t={ids[active(a)] for _,(a,y) in plays((side(*s,n=n),side(1,n=n)),roll)}
            turns.append((1+(roll[0]!=roll[1]),t))
        edges.append(turns)
    chart={}
    for i,s in enumerate(sides[1:],1):
        u=Q(-2 if len(s)==n else -1)
        chart[i,0]=(u,u,u,Q(-1))
    order=[]
    for i in range(1,len(sides)):
        order.extend((i,j) for j in range(i,len(sides)))
        order.extend((j,i) for j in range(i+1,len(sides)))
    for a,b in order:
        vals=[]
        for k in (1,0,2,3):
            vals.append(-sum(w*min(chart[b,z][k] for z in dest)
                             for w,dest in edges[a])/36)
        d=min(Q(1),2*vals[0])
        chart[a,b]=tuple([vals[0]]+[max(v,d) for v in vals[1:]])
    return [chart[k] for k in order]


with TemporaryDirectory(dir='build') as directory:
    base=Path(directory)
    db=base/'game'
    graph=base/'g'
    mask=base/'mask'
    export(3,graph)
    result=proof(3)
    # A valid bit mask constructed from exact prices. Refuse to drop
    # equalities here, since an offer could be the only attaining action.
    bits=[int(Q(-((-128*a)//1),64)>=min(c,j)) for a,b,c,j in result]
    if not 0<sum(bits)<len(bits) or not any(c!=j for a,b,c,j in result):
        raise ValueError('weak test')
    frame(mask,bits)
    for mode in ('owned','center'):
        extra=['mask='+str(mask)] if mode=='owned' else []
        run('build/vault','3','3',mode,db,*extra,'dump')
        run('build/check_vault','3','3',mode,db,graph,*extra)
        prices=rows(base/f'game.{mode}.full')
        expected=[r[:2] if mode=='owned' else r[2:] for r in result]
        if expected!=prices:
            raise ValueError(('Python oracle',mode))
    frame(mask,[0]*len(bits))
    run('build/vault','3','3','owned',db,'mask='+str(mask))
    run('build/vault','3','3','center',db,fail='proposed omission invalid')
    # Trigger a spill at six left, check checkpointing, then compare the
    # entire result with a full-memory run through both passes.
    export(6,graph)
    for mode in ('owned','center'):
        prefix=base/f'game.{mode}'
        out=run('build/vault','6','15',mode,db,'cap=3','stop=96')
        out=run('build/vault','6','15',mode,db,'cap=3','resume')
        if 'disk_peak=0 ' in out:
            raise ValueError('no eviction')
        path=Path(str(prefix)+'.rows')
        if path.read_bytes()!=Path(f'certs/vault6.{mode}.rows').read_bytes():
            raise ValueError(('restart',mode))
        run('build/check_vault','6','15',mode,db,graph,'cap=3')
        bad=bytearray(path.read_bytes());bad[0]^=1;path.write_bytes(bad)
        run('build/check_vault','6','15',mode,db,graph,fail='price or offer mismatch')
        path.write_bytes(Path(f'certs/vault6.{mode}.rows').read_bytes())
        if mode=='owned':
            run('build/check_vault','6','15',mode,db,graph)
        snap=Path(str(prefix)+'.state')
        bad=bytearray(snap.read_bytes());bad[-1]^=1;snap.write_bytes(bad)
        run('build/vault','6','15',mode,db,'cap=3','resume',fail='snapshot checksum')
    print('four exact fields over',len(result),'gammon positions, two spilled restores, five rejection tests')

from vault_query import chart as query,decision
prices,rolls,moves=query((6,6),(6,6))
if prices[2]!=Q(605455,629856) or decision(prices,rolls,2)!=('double','take'):
    raise ValueError('known equity')
if query((3,4),(1,2),n=15)!=query((3,4),(1,2)):
    raise ValueError('remapping of cone IDs')
prices,rolls,moves=query((1,),(1,)*15)
if prices!=(2,2,2,1) or moves[3][1,6][0][1][0].die!=6:
    raise ValueError('Jacoby or priority')
print('exact cube queries, sparse filter, activation and highest die passed')
