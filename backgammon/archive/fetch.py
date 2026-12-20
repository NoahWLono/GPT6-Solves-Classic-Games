"""Retrieve third-party reference material locally. Never replace a different version."""
from pathlib import Path
import hashlib
import urllib.request

base = Path(__file__).resolve().parent
(base / "raw").mkdir(exist_ok=True)
for row in (base / "sources.tsv").read_text().splitlines():
    name, expected, url = row.split("\t")
    path = base / "raw" / name
    data = path.read_bytes() if path.exists() else urllib.request.urlopen(url, timeout=45).read()
    got = hashlib.sha256(data).hexdigest()
    if got != expected:
        print(name, "different content", got, "review", url)
        if name.endswith(".pdf"):
            raise SystemExit(1)
    else:
        if not path.exists():
            path.write_bytes(data)
        print(name, "verified")
