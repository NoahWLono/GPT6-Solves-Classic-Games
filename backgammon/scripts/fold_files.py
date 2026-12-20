"""Stream versioned chunks of a Zstandard-compressed DFL1 archive."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import Popen, PIPE
import sys

LIMIT = 44*2**20


def check(ok, why):
    if not ok:
        raise ValueError(why)


def part(folder, i):
    return folder/f'part.{i:03d}'


def split(path, folder):
    folder.mkdir(exist_ok=True)
    packed = sha256()
    entries = []
    with path.open('rb') as f:
        while block := f.read(LIMIT):
            p = part(folder, len(entries))
            p.write_bytes(block)
            entries.append(f'{sha256(block).hexdigest()}  {p.name}')
            packed.update(block)
    check(entries, 'empty input')
    (folder/'manifest.sha256').write_text('\n'.join(entries)+'\n')
    (folder/'stream.sha256').write_text(packed.hexdigest()+'\n')
    print(path, path.stat().st_size, 'parts', len(entries), 'sha256', packed.hexdigest())


def join(folder, out):
    entries = (folder/'manifest.sha256').read_text().splitlines()
    check(len(entries) > 0, 'empty archive')
    packed = sha256()
    for i, entry in enumerate(entries):
        p = part(folder, i)
        chunk = p.read_bytes()
        check(0 < len(chunk) <= LIMIT and (i+1 == len(entries) or len(chunk) == LIMIT),
              f'length of {p}')
        check(entry == f'{sha256(chunk).hexdigest()}  {p.name}', f'digest of {p}')
        packed.update(chunk)
        out.write(chunk)
    check(packed.hexdigest() == (folder/'stream.sha256').read_text().strip(), 'stream digest')


def decode(folder, path, write):
    expected = [line.split()[0] for line in Path('certs', path.name[:-4]+'.sha256').read_text().splitlines()[:2]]
    check(len(expected) == 2, 'expected grid digests')
    with Popen(['zstd', '-dc'], stdin=PIPE, stdout=PIPE) as z:
        with Popen(['build/factor_fold', 'unpack', str(path) if write else '-'],
                   stdin=z.stdout, stdout=PIPE) as decoder:
            z.stdout.close()
            with z.stdin as stream:
                join(folder, stream)
            check(z.wait() == 0, 'Zstandard decompression')
            report = decoder.stdout.read().decode()
            check(decoder.wait() == 0, 'Bellman decode')
    sys.stdout.write(report)
    actual = [line.split()[0] for line in report.splitlines()]
    check(actual == expected, 'grid digest mismatch')
    print('Both reconstructed SHA-256 digests match.')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('action', choices=['split', 'check', 'unpack'])
    p.add_argument('id', choices=['fw4', 'fws4'])
    args = p.parse_args()
    root = Path('certs', args.id+'-fold')
    file = Path('build', args.id+'full')
    if args.action == 'split':
        split(file.with_suffix('.fold.zst'), root)
    else:
        decode(root, file, args.action == 'unpack')
