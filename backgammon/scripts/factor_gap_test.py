"""Both parity conventions, terminal widths, malformed and truncated pairs."""
from pathlib import Path
from struct import pack
import subprocess
import tempfile


def require(b):
    if not b:
        raise RuntimeError("gap codec test failed")


def test(old,reverse):
    s=1<<56
    h=(0x32465344,1,1,old,s,s+1,26,601)
    header=lambda flag,k:pack('<8Q',flag,*h[1:3],k,*h[4:])
    first=header(h[0],old)+pack('<601Q',*[s+j for j in range(601)])
    vals=[s+j+(-1 if reverse else 1)*(j%256) for j in range(601)]
    last=header(h[0],old+1)+pack('<601Q',*vals)
    stream=header(0x31475344,old+1)+bytes(j%256 for j in range(601))
    with tempfile.TemporaryDirectory(dir='build') as d:
        p=Path(d)/'before'
        p.write_bytes(first)
        def invoke(mode,src,success):
            v=subprocess.run(['build/factor_gap',mode,p],input=src,capture_output=True)
            require((v.returncode==0)==success)
            return v.stdout
        require(invoke('pack',last,True)==stream)
        require(invoke('unpack',stream,True)==last)
        for mode,buf in [('pack',last),('unpack',stream)]:
            for bad in (first,buf[:-1],buf+b'0',bytes([0])+buf[1:]):
                invoke(mode,bad,False)
        for diff in [-1,256]:
            invoke('pack',last[:64]+pack('<Q',s+(-diff if reverse else diff))+last[72:],False)
        p.write_bytes(first[:-1])
        invoke('pack',last,False)
        invoke('unpack',stream,False)


if __name__=='__main__':
    test(70,False)
    test(71,True)
    print('gap streams, both parities, widths 0..255 and malformed inputs passed')
