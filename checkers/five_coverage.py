"""Audit the five-piece board-only inventory without conflating it with histories."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
import struct
import numpy as np

B = Path("build")
REC = np.dtype([("key","<u8"),("tag","<u4")])


def expected(rm,rk,wm,wk):
    # Red man squares: four exclusive plus 24 shared with White.
    sets = sum(comb(24,s)*comb(4,rm-s)*comb(28-s,wm) for s in range(rm+1))
    return 2*sets*comb(32-rm-wm,rk+wk)*comb(rk+wk,rk)


def source(m):
    r,k,w,l = m
    if r+w == 0:
        return "5k", b"CHK2", 5, "wire-5k.txt"
    if r+w == 1:
        if r:
            return ("5m" if not k else f"5m-r{k}", b"CHK3" if not k else b"CHK5",
                    k or 5, "replay-summary.txt" if not k else f"mixed-lean-r{k}.log")
        return f"5m-w{l}", b"CHK6", l, f"mixed-white-lean-w{l}.log"
    if r == w == 1:
        return ("5m-two-seed" if k == 0 else f"5m-two-r{k}", b"CHK7", k,
                "two-man-seed-lean.log" if k == 0 else
                "two-man-lean-r3.log" if k == 3 else f"two-man-lean-fast-r{k}.log")
    if not r or not w:
        men,colour,own = (r,0,k) if r else (w,1,l)
        mode = f"{men}-{colour}-{own}"
        return f"5same-{mode}", b"CHK8", 8*men+4*colour+own, f"same-lean-{mode}.log"
    tag = "".join(map(str,m))
    return f"5multi-{tag}", b"CHK9", 512*r+64*k+8*w+l, f"multi-lean-{tag}.log"


def raw(stem,magic,mode):
    path=B/f"certificate-{stem}.bin"
    with path.open("rb") as f:
        if f.read(8)!=struct.pack("<4sI",magic,mode):
            raise ValueError(f"{path}: wrong header")
    return np.memmap(path,dtype=REC,mode="r",offset=8)


def ratings(records):
    out=np.zeros(4,dtype=np.int64)
    for i in range(0,len(records),262144):
        out+=np.bincount((records["tag"][i:i+262144]&3),minlength=4)
    if out[3]:
        raise ValueError("invalid outcome tag")
    return out[:3]


def all_kings():
    records=raw("5k",b"CHK2",5)
    out=Counter()
    for i in range(0,len(records),262144):
        sub=records[i:i+262144]
        mask=sub["key"]>=2**36
        keys=sub["key"][mask]>>1
        kinds=np.zeros(len(keys),dtype=np.int64)
        for _ in range(5):
            kinds+=(keys&3)==1
            keys>>=7
        val = sub["tag"][mask]&3
        for k in range(1,5):
            for t,count in enumerate(np.bincount(val[kinds==k],minlength=4)):
                if t==3 and count: raise ValueError("invalid king tag")
                if t<3: out[k,t]+=int(count)
    return out


def main():
    shapes=[m for m in product(range(6),repeat=4) if sum(m)==5 and sum(m[:2]) and sum(m[2:])]
    kings=all_kings()
    total=np.zeros(3,dtype=np.int64)
    print("signature draws wins losses")
    for m in shapes:
        stem,magic,mode,log=source(m)
        raw_log=(B/log).read_text()
        records=raw(stem,magic,mode)
        receipt = (f"states={len(records)}" if log == "replay-summary.txt" else f"Accepted {len(records)} states")
        assert receipt in raw_log, (m,log,receipt)
        result = np.array([kings[m[1],i] for i in range(3)]) if stem=="5k" else ratings(records)
        assert result.sum()==expected(*m), (m,result,expected(*m))
        total+=result
        print("".join(map(str,m)),*result)
    print(f"{len(shapes)} signatures, {total.sum():,} two-sided five-piece board/turn pairs.")
    print(f"W={total[1]:,} L={total[2]:,} D={total[0]:,}. No history claim.")


if __name__=="__main__":
    main()
