"""Cross-check the residual verifier and test corruption detection."""
import struct
import tempfile
import subprocess as sp
from pathlib import Path
from verify import export,verify,require
with tempfile.TemporaryDirectory(dir='build') as root:
    out = Path(root)/'out'
    g = Path(root)/'graph'
    export(2,g)
    sp.run(['build/bounds','2',out],check=True)
    old = out.read_bytes()
    piped = sp.check_output(['build/bounds','2','-'])
    require(old==piped,'stream generation')
    grid = Path(root)/'stream.dsc'
    sp.run(['build/codec','pack','28','4','1','-',grid],input=piped,check=True)
    require(sp.check_output(['build/codec','unpack',grid])==old,'stream encoding')
    Path(str(out)+'.done').write_text('28 1\n')
    sp.run(['build/bounds','2',out,'resume'],check=True)
    require(old==out.read_bytes(),'different output after resuming')
    cmd = ['build/check_bounds',g,out]
    sp.run(cmd,check=True)
    values,scale = verify('certs/win2.txt',('win',2))
    for (a,b),v in values.items():
        if not b:
            continue
        approx = struct.unpack_from('<i',old,4*(b*28+a))[0]
        require(abs((2*v-scale)*(2**30-1)-approx*scale)<=5*scale,(a,b))
    out.write_bytes(old[:-4]+bytes(4))
    require(sp.run(cmd).returncode!=0,'corruption passed')
