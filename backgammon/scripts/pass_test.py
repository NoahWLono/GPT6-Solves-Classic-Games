"""Run after the pass decoder. Exercise corruption rejection and the reader."""
from contextlib import closing
from pathlib import Path
import struct
import subprocess
import tempfile

from safe_policy import Money, S


def reject(*cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 1 or not p.stderr:
        raise ArithmeticError(f'bad rejection {cmd!r}')
    print('rejected', Path(cmd[0]).name, p.stderr.rstrip())


def corruption():
    ref = Path('build/decoded-live1')
    with tempfile.TemporaryDirectory(dir='build') as tmp:
        f = Path(tmp) / 'test'
        seed = f.with_suffix('.seed')
        data = ref.with_suffix('.raw.seed').read_bytes()
        for broken in (data[1:], data[:-1], data + b'\0',
                       data[:64] + struct.pack('<q', 3*S+1) + data[72:]):
            seed.write_bytes(broken)
            reject('build/block_sweep', '1', f, 'rank', '1', 'resume')
        f.write_text('0 0\n')
        reject('build/check_fine', '1', ref.with_suffix('.raw'), f)
        data = bytearray(ref.with_suffix('.raw').read_bytes())
        # The live (1,1) price with opponent ownership is a certain double win.
        offset = (26+1)*64
        struct.pack_into('<qq', data, offset, 0, 0)
        f.write_bytes(data)
        reject('build/check_fine', '1', f, ref.with_suffix('.txt'))
        f.write_bytes(bytes(26*26*4))
        reject('build/check_weights', '1', ref.with_suffix('.guard'), f, '256')


def read():
    for n, x, y, dice in ((1, (1,), (1,), (1, 2)), (2, (21, 23), (20, 24), (6, 5)),
                          (2, (21, 25), (3,), (3, 3))):
        for variant in ('live', 'late'):
            with closing(Money(n, variant, bar=True)) as db:
                for r in range(4):
                    l, u = db.value(x, y, r)
                    move, reply = db.decide(x, y, r)
                    if not -3 <= l <= u <= 3 or (u-l)*S > 70:
                        raise ArithmeticError('bad bracket')
                    if n == 1 and l != (1 if variant == 'late' or r == 3 else 2):
                        raise ArithmeticError('bad terminal')
                    raised = (move, reply) == ('double', 'take')
                    j, tr = db.play(x, y, 0 if raised else r, dice)
                    if j >= 3 and db.advance(x, y, r, dice, j, raised) is not None:
                        raise ArithmeticError('optimal play triggered guard')
                    print(variant, x, y, r, move, reply, dice, j, tr)


if __name__ == '__main__':
    corruption()
    read()
