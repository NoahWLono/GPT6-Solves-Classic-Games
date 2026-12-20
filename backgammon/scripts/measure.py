"""Measure a single child. Peak RSS in KiB on Linux."""
import sys, time, resource, subprocess
t = time.monotonic()
result = subprocess.run(sys.argv[1:])
r = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"{sys.argv[1:]} status={result.returncode} wall={time.monotonic()-t:.3f}s "
      f"cpu={r.ru_utime+r.ru_stime:.3f}s rss={r.ru_maxrss}KiB",file=sys.stderr,flush=True)
raise SystemExit(result.returncode)
