"""Round trips, independent policy checks and rejection tests for DCF1."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from chapter_fold import pack, decode
from chapters import compile_plan
from chapters_oracle import compare
from fold_files import check


def call(*args, data=None, error=None, threads=1):
    p = subprocess.run(args, capture_output=True, input=data,
                       env={**os.environ, 'OMP_NUM_THREADS': str(threads)})
    if error is None:
        check(p.returncode == 0, (args, p.stderr))
    else:
        check(p.returncode != 0 and error in p.stderr, (args, p.stderr))
    return p.stdout


def trial(base, n, mode, limit):
    src, arc, dst = (base/k for k in ('src', 'arc', 'dst'))
    src.mkdir(parents=True)
    (src/'plan').write_text(compile_plan(n, mode, limit))
    call('build/chapters', src)
    call('python3', 'scripts/chapter_files.py', 'manifest', src, arc)
    # Single-checker matches have additional ties among distinct opening
    # contexts. Use the full rational oracle for every such interval.
    flags = [] if n == 1 and mode == 'match' else ['exact']
    call('build/check_chapters', src, *flags)
    os.environ['OMP_NUM_THREADS'] = '1'
    pack(src, arc)
    os.environ['OMP_NUM_THREADS'] = '2'
    decode(arc)
    decode(arc, dst)
    call('build/check_chapters', dst, *flags)
    if not flags:
        compare(dst)
    for f in src.glob('v*'):
        check(f.read_bytes() == (dst/f.name).read_bytes(), 'raw data')
    stream = call('build/chapter_fold', 'pack', src)
    check(stream == call('build/chapter_fold', 'pack', dst, threads=2), 'threads')
    for damaged, msg in ((b'\0'+stream[1:], b'header'), (stream+b'!', b'trailing'),
                         (stream[:40]+b'!'+stream[41:], b'plan mismatch'),
                         (stream[:-1], b'short')):
        call('build/chapter_fold', 'check', dst, data=damaged, error=msg)
    print(n, mode, limit, len(stream), 'bytes, equal raw files, replay and rejection tests passed')


if __name__ == '__main__':
    with TemporaryDirectory(dir='build') as tmp:
        for n, mode, limit in [(1,'match',5),(2,'match',2),(2,'money',2),(2,'late',4)]:
            trial(Path(tmp)/f'{n}{mode}', n, mode, limit)
