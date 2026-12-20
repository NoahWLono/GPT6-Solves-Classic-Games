"""Reproduce small global enclosure certificates. Inputs are the shipped raw archives."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import lzma
import struct
import subprocess
import sys


def run(*cmd):
    subprocess.run(cmd,check=True)


def inputs(kind,n):
    run(sys.executable,'scripts/contact_files.py','unpack',str(n),'--kind',kind)
    return Path(f'build/{kind}{n}.audit')


def case(mode,n,late,k,out):
    variant='late' if late else 'live'
    cube=inputs(variant,n)
    plain=inputs('single' if late else 'contact',n) if n==2 else '-'
    cols=351 if n==2 else 26
    path=out/'witness.bin'
    arc=Path('certs/corridor',f'{variant}{n}.xz')
    common=[str(n),cube,plain,str(k)]
    if mode=='generate':
        run('build/corridor',*common,'500',path)
    else:
        path.write_bytes(lzma.decompress(arc.read_bytes()))
    cmd=['build/check_corridor',*common,path]+(['late'] if late else [])
    run(*cmd)
    data=path.read_bytes()
    if mode=='generate':
        arc.parent.mkdir(parents=True,exist_ok=True)
        arc.write_bytes(lzma.compress(data,preset=3))
    print(arc,arc.stat().st_size,'bytes',flush=True)
    def reject(file,offset,fmt,word,why):
        original=file.read_bytes()
        change=bytearray(original)
        struct.pack_into('<'+fmt,change,offset,word)
        # Never overwrite an input archive or a verified database.
        corrupt=out/'bad.bin'
        corrupt.write_bytes(change)
        fail=subprocess.run([corrupt if x==file else x for x in cmd],capture_output=True,text=True)
        if fail.returncode!=1 or why not in fail.stderr:
            raise RuntimeError(('expected rejection',why,fail.returncode,fail.stderr))
    reject(path,0,'q',0,'outer terminal')
    reject(path,32*(cols+1),'q',1<<49,'outer range')
    # A live legal board. Violating the direction must be rejected
    # even when the integer itself is within the permitted range.
    reject(path,32*(cols+1),'q',4<<28,'direction')
    reject(cube,0,'i',-(2<<28),'terminal')
    if n==2:
        reject(plain,0,'q',0,'plain range')
    print('negative checks passed',flush=True)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['check','generate'])
    a=p.parse_args()
    with TemporaryDirectory(dir='build') as folder:
        for n,late,k in [(1,False,0),(1,True,0),(2,False,2),(2,True,0)]:
            case(a.mode,n,late,k,Path(folder))
