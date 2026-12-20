"""Lossless DCF1 compression and integrity checks of bounded-stake price tables."""
from argparse import ArgumentParser
from pathlib import Path
from shutil import copyfile
from subprocess import PIPE, Popen
from tempfile import TemporaryDirectory

from chapter_files import files, digest
from fold_files import check, join, split


def expected(arc):
    plan = arc/'plan'
    lines = (arc/'SHA256SUMS').read_text().splitlines()
    names = files(plan)
    check(len(lines) == len(names) and lines[0] == f'{digest(plan)}  plan', 'plan digest')
    for line, name in zip(lines, names):
        check(line[64:] == f'  {name}' and len(bytes.fromhex(line[:64])) == 32, 'manifest')
    return lines[1:]


def pack(folder, arc, binary='build/chapter_fold'):
    goals = expected(arc)
    check((folder/'plan').read_bytes() == (arc/'plan').read_bytes(), 'different source plan')
    with TemporaryDirectory(dir=folder) as tmp:
        dest = Path(tmp)/'chapter.zst'
        with Popen([binary, 'pack', folder], stdout=PIPE) as producer:
            with dest.open('wb') as out, Popen(['zstd', '-T1', '-7c'], stdin=producer.stdout,
                                               stdout=out) as z:
                producer.stdout.close()
                check(z.wait() == 0, 'compression failed')
                check(producer.wait() == 0, 'packing failed')
        for row in goals:
            check(digest(folder/row[66:]) == row[:64], 'source mismatch')
        split(dest, arc/'fold')


def decode(arc, folder=None, binary='build/chapter_fold'):
    goals = expected(arc)
    write = folder is not None
    if write:
        folder.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=folder or Path('build')) as tmp:
        stage = Path(tmp)
        copyfile(arc/'plan', stage/'plan')
        with Popen(['zstd', '-dc'], stdin=PIPE, stdout=PIPE) as z:
            with Popen([binary, 'unpack' if write else 'check', stage],
                       stdin=z.stdout, stdout=PIPE) as decoder:
                z.stdout.close()
                with z.stdin as out:
                    join(arc/'fold', out)
                rows = decoder.stdout.read().decode().splitlines()
                check(z.wait() == 0, 'decompression')
                check(decoder.wait() == 0, 'decoding')
        check(rows == goals, 'raw digest mismatch')
        if write:
            for row in rows:
                check(digest(stage/row[66:]) == row[:64], 'written file digest mismatch')
            for name in files(arc/'plan'):
                (stage/name).replace(folder/name)
            (folder/'cursor').unlink(missing_ok=True)
        print(arc, len(rows), 'raw digests matched' + (f' written to {folder}' if write else ''))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('command', choices=['pack', 'check', 'unpack'])
    p.add_argument('name', choices=['ch3match', 'ch3money', 'ch3late', 'ch2eleven'])
    a = p.parse_args()
    archive = Path('certs', a.name)
    source = Path('build', a.name)
    if a.command == 'pack':
        pack(source, archive)
    else:
        decode(archive, source if a.command == 'unpack' else None)
