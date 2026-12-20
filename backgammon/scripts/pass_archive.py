"""Restore four unrestricted money tables by one sweep from the bar."""
import argparse
from hashlib import sha256
import lzma
import os
from pathlib import Path
from struct import iter_unpack, unpack_from
import subprocess


ROOT = Path('certs/pass')
MANIFEST = ROOT / 'manifest.sha256'


def run(*cmd):
    print('+', *cmd, flush=True)
    subprocess.run(cmd, env={**os.environ, 'OMP_NUM_THREADS': '1'}, check=True)


def replay(mode, n, late):
    tag = ('late' if late else 'live') + str(n)
    path = Path(f'build/decoded-{tag}.raw')
    points = path.with_suffix('.txt')
    seed = path.with_suffix('.raw.seed')
    cert = ROOT / f'{tag}.seed.xz'
    if mode == 'pack':
        data = Path(f'build/pass-{tag}-rank.raw.seed').read_bytes()
        cert.write_bytes(lzma.compress(data, preset=6))
    data = lzma.decompress(cert.read_bytes(), memlimit=64 << 20)
    rows, kept = (601, 25) if n == 1 else (106552, 8476)
    header = unpack_from('<8Q', data)
    if (header[:4] != (0x3153505344, n, int(late), 1 << 56) or
            header[5:] != (rows, kept, 4) or len(data) != 64 + 32 * kept):
        raise ValueError(f'bad seed for {tag}')
    print(tag, 'saved at', header[4], 'rows', rows, 'kept', kept,
          'seed bytes', len(data), 'xz bytes', cert.stat().st_size, flush=True)
    seed.write_bytes(data)
    run('build/block_sweep', str(n), path, 'rank', '1', 'resume',
        *(('late',) if late else ()))
    # Preserve the original seed. The next seed is a product of decoding.
    seed.write_bytes(data)
    run('build/cube_lift', str(n), path, points)
    # Recreate the independent safe-policy guard without any other archives.
    coarse = Path(f'build/decoded-{tag}.guard')
    weight = Path(f'build/decoded-{tag}.weight')
    horizon = (36 if late else 33) if n == 1 else (120 if late else 119)
    scoring = ('single',) if late else ()
    run('build/cutoff', str(n), '-', str(horizon+1), *scoring, f'out={coarse}')
    width = max(u-l for l, u in iter_unpack('<ii', coarse.read_bytes()))
    if width > 128:
        raise ValueError("cutoff guard too wide")
    print('horizon', horizon, 'coarse width', width, flush=True)
    run('build/weights', str(n), coarse, weight, '300', '256')
    if mode != 'unpack':
        run('build/check_weights', str(n), coarse, weight, '256')
        run('build/check_fine', str(n), path, points, *scoring)
    return ''.join(f'{sha256(f.read_bytes()).hexdigest()}  {f}\n'
                   for f in (seed, path, points, coarse, weight))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('pack', 'verify', 'unpack'))
    mode = parser.parse_args().mode
    if mode == 'pack':
        ROOT.mkdir(parents=True, exist_ok=True)
    record = ''.join(replay(mode, n, late) for n in (1, 2) for late in (False, True))
    if mode == 'pack':
        MANIFEST.write_text(record)
    if record != MANIFEST.read_text():
        raise ValueError("bar recovery digests disagree with reference")
    print(record, end='')


if __name__ == '__main__':
    main()
