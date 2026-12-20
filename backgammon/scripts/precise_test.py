"""Replay, restore successively, then reject damaged files."""
import os
from pathlib import Path
import resource
import subprocess
import tempfile

import verify
from precise_query import solve as exact

resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def run(*cmd, reject=None):
    p = subprocess.run(cmd, capture_output=True, text=True,
                       env=dict(os.environ, OMP_NUM_THREADS='2', OMP_WAIT_POLICY='PASSIVE'))
    if reject is None:
        if p.returncode:
            raise RuntimeError((cmd, p.stderr))
    elif p.returncode == 0 or reject not in p.stderr:
        raise RuntimeError(('failure expected', reject, cmd, p.stderr))


def spoil(file):
    x = bytearray(file.read_bytes())
    x[-1] ^= 1
    file.write_bytes(x)


with tempfile.TemporaryDirectory(dir='build') as tmp:
    db = Path(tmp) / 'restart'
    full = Path(tmp) / 'fresh'
    graph = Path(tmp) / 'g'
    verify.export(6, graph)
    run('build/precise', '6', full, 'dump')
    run('build/precise', '6', db, 'dump', 'stop=203')
    # Extra, uncommitted suffixes should be removed on restart.
    for suffix in ('.rows', '.exceptions', '.full'):
        with db.with_suffix(suffix).open('ab') as f:
            f.write(b'after checkpoint')
    run('build/precise', '6', db, 'dump', 'resume', 'stop=501')
    run('build/precise', '6', db, 'dump', 'resume')
    for suffix in ('.rows', '.exceptions', '.full'):
        data = db.with_suffix(suffix).read_bytes()
        if data != full.with_suffix(suffix).read_bytes():
            raise ValueError('restore ' + suffix)
        if suffix != '.full' and data != Path('certs/precise6'+suffix).read_bytes():
            raise ValueError('reference ' + suffix)
    run('build/check_precise', graph, db)
    for x,y in [((1,),(4,)),((2,3,4),(3,5,6)),((2,5,5),(1,1,1)),
                ((1,3,4,4),(1,3,4,4)),((2,3,4,6,6,6),(1,2,3,4,5,6))]:
        if exact(x,y) != exact(x,y,db.with_suffix('.full'),6):
            raise ValueError('direct query / dump mismatch')
    e,chart=exact((1,),(1,)*15)
    if e!=2 or chart[1,6][0][1][0].die!=6:
        raise ValueError('gammon or die priority')
    spoil(db.with_suffix('.state'))
    run('build/precise', '6', db, 'dump', 'resume', reject='checkpoint checksum')
    spoil(db.with_suffix('.rows'))
    run('build/check_precise', graph, db, reject='exact values do not match')
    full.with_suffix('.exceptions').write_bytes(b'forged')
    run('build/check_precise', graph, full, reject='trailing')
print('exact home sweep, graph replay, two restores and three rejections passed')
