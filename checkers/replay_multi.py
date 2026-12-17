"""Build and independently replay five-piece mixed multi-men signatures."""
import argparse
from itertools import product
from pathlib import Path
import subprocess
import sys

BUILD = Path("build")
FOUR = BUILD / "certificate-4.bin"


def name(m):
    return "".join(map(str, m))


def path(m):
    r, rk, w, wk = m
    if not r or not w:
        c, men, own = (0, r, rk) if r else (1, w, wk)
        return BUILD / f"certificate-5same-{men}-{c}-{own}.bin"
    if r+w == 2:
        return BUILD / ("certificate-5m-two-seed.bin" if rk == 0 else f"certificate-5m-two-r{rk}.bin")
    return BUILD / f"certificate-5multi-{name(m)}.bin"


def call(args, log):
    with log.open("w") as out:
        subprocess.run(args, stdout=out, stderr=subprocess.STDOUT, check=True)
    print(f"{log.name}: {log.read_text().strip().splitlines()[-1]}", flush=True)


def promote_index(dep):
    cache = BUILD / ("idx-"+dep.name)
    if not cache.exists() or dep.stat().st_mtime_ns > cache.stat().st_mtime_ns:
        subprocess.run([sys.executable,"checkers/dependency_index.py","build",dep,cache],check=True)
    subprocess.run([sys.executable,"checkers/dependency_index.py","audit",dep,cache],check=True)
    return cache


def run(m, lean, indexed=False):
    r,rk,w,wk = m
    tag, dest = name(m), path(m)
    red, white = path((r-1,rk+1,w,wk)), path((r,rk,w-1,wk+1))
    log = BUILD / f"multi-lean-{tag}.log"
    build = BUILD / f"multi-cxx-{tag}.log"
    if log.exists() and dest.exists() and "\nAccepted " in "\n"+log.read_text():
        return
    if not dest.exists() or not build.exists() or "states=" not in build.read_text():
        if indexed:
            red_cache, white_cache = (promote_index(dep) for dep in (red, white))
        else:
            red_cache, white_cache = red, white
        call([BUILD/"tablebase", "--multi-men-slice", BUILD/"index-4.bin", red_cache, white_cache,
              dest, *map(str,m)], build)
    call([lean, FOUR, red, white, dest], log)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--max-men", type=int, choices=(3,4,5), default=5)
    cli.add_argument("--only", type=str)
    cli.add_argument("--checker", type=Path, default=BUILD/"wire-native/check-multi")
    cli.add_argument("--indexed", action="store_true", help="Use independently audited read-only promotion indexes.")
    args = cli.parse_args()
    shapes = [m for m in product(range(5),repeat=4) if sum(m)==5 and
              m[0] and m[2] and 3<=m[0]+m[2]<=args.max_men]
    for m in sorted(shapes,key=lambda x:(x[0]+x[2],x[1]>0 and x[3]>0,x)):
        if args.only and args.only != name(m):
            continue
        run(m,args.checker,args.indexed)
        opposite = (*m[2:],*m[:2])
        other_log = BUILD / f"multi-lean-{name(opposite)}.log"
        if other_log.exists() and "\nAccepted " in "\n"+other_log.read_text():
            call([sys.executable,"checkers/mirror_audit.py","0",path(m),path(opposite),
                  "--multi-men",name(m)], BUILD/f"multi-mirror-{min(name(m),name(opposite))}.log")
