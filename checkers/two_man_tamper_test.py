"""Require lean replay to reject a malformed, incomplete, and mislabelled seed."""
import argparse
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def rejected(check, dependencies, path, diagnostic):
    result = subprocess.run([check, *dependencies, path], capture_output=True, text=True)
    if result.returncode == 0 or diagnostic not in result.stderr:
        raise RuntimeError(f"Expected {diagnostic!r}: {result.returncode}\n{result.stdout}\n{result.stderr}")
    print(f"Rejected {path.name}: {diagnostic}", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("checker", type=Path)
    cli.add_argument("four", type=Path)
    cli.add_argument("red", type=Path)
    cli.add_argument("white", type=Path)
    cli.add_argument("seed", type=Path)
    a = cli.parse_args()
    inputs = [a.four, a.red, a.white]
    with tempfile.TemporaryDirectory(dir=a.seed.parent) as tmp:
        root = Path(tmp)
        bad_header = root / "bad-header.bin"
        bad_header.write_bytes(struct.pack("<4sI", b"CHK7", 4))
        rejected(a.checker, inputs, bad_header, "invalid CHK7 seed header")

        incomplete = root / "missing-row.bin"
        shutil.copyfile(a.seed, incomplete)
        with incomplete.open("r+b") as f:
            f.truncate(incomplete.stat().st_size - 12)
        rejected(a.checker, inputs, incomplete, "wrong CHK7 seed size")
        incomplete.unlink()

        flipped = root / "flipped-label.bin"
        shutil.copyfile(a.seed, flipped)
        with flipped.open("r+b") as f:
            f.seek(8)
            _key, tag = struct.unpack("<QI", f.read(12))
            f.seek(16)
            # A decisive label becomes a draw, or a draw becomes rank-zero win.
            f.write(struct.pack("<I", 1 if (tag & 3) == 0 else 0))
        rejected(a.checker, inputs, flipped, "invalid CHK7 W/L/D proof at")
