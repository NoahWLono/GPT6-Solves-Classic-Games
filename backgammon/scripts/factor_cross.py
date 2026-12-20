"""Cross-check packed wide prices against the original graph certificates."""
from contextlib import closing
from hashlib import sha256
from pathlib import Path
import lzma
import struct

from factor_query import PackedPolicy,D


def check(n):
    name=f'contact{n}'
    with closing(PackedPolicy(f'build/fw{n}full',f'certs/fw{n}.delta.xz')) as db:
        m=db.m
        with lzma.open(f'certs/lift-{name}.xz','rt') as f:
            old=dict(tuple(map(int,line.split())) for line in f)
        if old.keys()!=db.refined.keys():raise ValueError('correction set')
        occ=[sum(1<<p for p in set(x) if 0<p<=24) for x in db.sides]
        deny=[sum(1<<p for p in x) for x in db.blocked]
        i=0
        live=0
        digest=sha256()
        same=inside=0
        fields=struct.Struct('<Q')
        bounds=struct.Struct('<qq')
        for path in sorted(Path('certs').glob(f'{name}.??.xz')):
            data=lzma.decompress(path.read_bytes())
            digest.update(data)
            for lower,upper in bounds.iter_unpack(data):
                a,b=divmod(i,m)
                if a and b and not (deny[a]&occ[b]):
                    p=64+8*live
                    lo=fields.unpack_from(db.db[0],p)[0]-db.bias
                    hi=fields.unpack_from(db.db[1],p)[0]-db.bias
                    if lo>upper or hi<lower:raise ValueError(('disjoint',i))
                    same+=(lo==lower and hi==upper)
                    inside+=(lo>=lower and hi<=upper)
                    if i in old and lower*D+old[i]*36**2!=lo*D+db.refined[i]:
                        raise ValueError(('point mismatch',i))
                    live+=1
                i+=1
        if (i!=m*m or live!=(len(db.db[0])-64)//8 or
            digest.hexdigest()!=Path(f'certs/{name}.sha256').read_text().split()[0]):
            raise ValueError('size or digest')
        print('n',n,'overlap',live,'inside earlier',inside,'same raw',same,'identical exact points',len(old))


if __name__=='__main__':
    check(2)
    check(3)
