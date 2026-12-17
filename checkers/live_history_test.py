"""Exercise guarded reuse with an older legal trace, a bad edge, and the cap."""
import argparse
import subprocess
import tempfile
from pathlib import Path


def key(red, white, turn):
    packed = 1
    for square, code in sorted([(red, 1)] + ([] if white is None else [(white, 3)])):
        packed = 128 * packed + 4 * square + code
    return 2 * packed + turn


def run(checker):
    old = [key(*p) for p in [(0, 1, 1), (0, 6, 0), (4, 6, 1), (4, 1, 0), (0, 1, 1), (0, 5, 0)]]
    root, leaf = old[-1], key(9, None, 1)
    with tempfile.TemporaryDirectory() as tmp:
        witness = Path(tmp) / "witness.csv"
        trace = Path(tmp) / "trace.txt"
        witness.write_text(f"key,tag,rank,lead,choice\n{root},W,1,1,{leaf}\n{leaf},L,0,0,0\n")
        cases = [
            (old[1:], 0, "quiet ply count 5", True),
            (old[1:], 1, "illegal trace transition", False),
            (old[1:5] * 20 + old[-1:], 0, "guard declined reuse", False),
        ]
        for moves, flag, signal, success in cases:
            trace.write_text(f"{old[0]}\n"+"".join(f"{k},{flag}\n" for k in moves))
            got = subprocess.run([checker, witness, trace], capture_output=True, text=True, check=False)
            if (got.returncode == 0) != success or signal not in got.stdout + got.stderr:
                raise SystemExit(f"Unexpected checker result: {got.stdout}\n{got.stderr}")
            print(f"Passed: {signal}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker")
    run(parser.parse_args().checker)
