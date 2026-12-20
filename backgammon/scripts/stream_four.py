"""Recover the four-left reference as a validated sequential stream."""
import hashlib
import lzma
from pathlib import Path
import sys
from race_archive import BATCH,COUNT,BASE,decode

s=hashlib.sha256()
for i,first in enumerate(range(0,COUNT,BATCH)):
    blob=decode(lzma.decompress(Path(f'certs/race4.{i:02}.xz').read_bytes()),min(BATCH,COUNT-first))
    s.update(blob)
    sys.stdout.buffer.write(blob)
    del blob
if s.hexdigest()!=BASE.read_text().split()[0]:raise ValueError('prior digest')
