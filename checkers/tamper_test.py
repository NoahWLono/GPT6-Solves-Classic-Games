"""Negative tests for the Lean certificate executable, local fixture only."""
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

checker = Path(sys.argv[1]).resolve()
data = Path(sys.argv[2]).read_bytes()
key, value = struct.unpack_from("<II", data, 8)
tests = {
    "bad-header": (b"BAD!" + data[4:], "invalid CHK1"),
    "trailing-byte": (data + b"x", "record alignment"),
    "missing-row": (data[:8] + data[16:], "wrong row count"),
    "duplicate-key": (data[:16] + data[8:12] + data[20:], "duplicate key"),
    "wrong-label": (data[:8] + struct.pack("<II", key, (value & ~3) | (2 if value & 3 == 1 else 1)) + data[16:], "certificate condition failed"),
    "terminal-rank": (data[:8] + struct.pack("<II", key, value + 4) + data[16:], "nonzero terminal rank"),
}
with tempfile.TemporaryDirectory(prefix="checkers-negative-") as tmp:
    for name, (fixture, expected) in tests.items():
        p = Path(tmp) / (name + ".bin")
        p.write_bytes(fixture)
        run = subprocess.run([checker, p], text=True, capture_output=True, check=False)
        if run.returncode == 0 or expected not in run.stderr:
            raise AssertionError(f"{name}: {run.returncode}: {run.stdout} {run.stderr}")
        print(f"Rejected {name}: {expected}")
