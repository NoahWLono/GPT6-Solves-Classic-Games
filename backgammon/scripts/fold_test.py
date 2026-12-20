"""Round-trip even and odd packed Bellman updates and reject broken inputs."""
from hashlib import sha256
from os import environ
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory


def invoke(args, data=b'', ok=True, threads='2'):
    p = run(args, input=data, stdout=PIPE, stderr=PIPE,
            env={**environ, 'OMP_NUM_THREADS': threads, 'OMP_WAIT_POLICY': 'PASSIVE'})
    if p.returncode != (0 if ok else 1):
        raise RuntimeError((args, p.returncode, p.stderr[-500:]))
    return p.stdout


def check(cond, what):
    if not cond:
        raise RuntimeError(what)


def test(root, count, iteration, singles):
    base = root/'run'
    invoke(['build/factor_wide', str(count), str(base), str(iteration)] +
           (['late'] if singles else []))
    old, new = base.with_suffix('.prev'), base.with_suffix('.last')
    latest = new.read_bytes()
    pack = ['build/factor_fold', 'pack', str(old)]
    unpack = ['build/factor_fold', 'unpack', str(root/'copy')]
    enc = invoke(pack, latest)
    check(len(enc) < len(latest) + old.stat().st_size, 'not reduced')
    ans = invoke(unpack, enc).splitlines()
    digest = invoke(unpack[:-1]+['-'], enc, threads='1').splitlines()
    for i, f in enumerate((old, new)):
        raw = f.read_bytes()
        check(raw == (root/('copy'+f.suffix)).read_bytes(), 'different table')
        for result in (ans, digest):
            check(sha256(raw).hexdigest().encode() == result[i].split()[0], 'digest')
    invoke(pack, latest[:-1], False)
    invoke(pack, old.read_bytes(), False)
    invoke(pack, latest+b'x', False)
    for damaged in (enc[:60], enc[:-1], b'*'+enc[1:], enc+b'x', enc[:24]+bytes(8)+enc[32:]):
        invoke(unpack, damaged, False)
    # A price change need not be a format error. In that case the expected
    # cryptographic digest, followed by the full policy proof, binds the data.
    change = enc[:-8]+bytes([enc[-8]^1])+enc[-7:]
    other = invoke(unpack[:-1]+['-'], change, threads='3').splitlines()
    check(other[0].split()[0] != digest[0].split()[0], 'price damage missed')
    print('round trip and corruption checks', count, iteration, 'singles', singles,
          'original bytes', len(latest)+old.stat().st_size, 'encoded', len(enc))


if __name__ == '__main__':
    with TemporaryDirectory(dir='build') as tmp:
        for n, it in ((1, 113), (2, 366)):
            for mode in (False, True):
                test(Path(tmp), n, it, mode)
