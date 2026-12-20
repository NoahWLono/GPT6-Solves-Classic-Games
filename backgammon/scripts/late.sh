#!/bin/sh
# Build, verify, pack and independently reconstruct the late-game cube files.
set -eu
n=${1:-3}
case "$n" in 1|2|3) ;; *) echo "pass a checker count in {1,2,3}" >&2; exit 2;; esac
make build/livecube build/cutoff build/weights build/check_weights build/check_live build/stake build/wins
run_measured() {
    logfile="build/$1$n.txt"
    shift
    python3 scripts/measure.py "$@" >"$logfile" 2>&1 || { tail -10 "$logfile"; exit 1; }
    tail -2 "$logfile"
}
raw="build/late$n.raw"
if [ -z "${SKIP_SOLVE:-}" ]; then
    run_measured late build/livecube "$n" "$raw" 400 single
fi
steps=$(sed -n 's/^step=\([0-9][0-9]*\) .*/\1/p' "build/late$n.txt"|tail -1)
test -n "$steps"
run_measured lcut build/cutoff "$n" "$raw" "$steps" single "out=build/lprevious$n.raw"
run_measured lweight build/weights "$n" "$raw" "build/lweight$n.raw" 280
run_measured lcheck-weight build/check_weights "$n" "$raw" "build/lweight$n.raw"
run_measured lwins build/wins "$n" "$raw" "build/lwins$n.raw"
run_measured lpair build/stake "$n" "$raw" "build/lpair$n.raw" 400 pair
run_measured lcheck build/check_live "$n" "$raw" "build/lpair$n.raw" "build/lwins$n.raw" single
for k in late lwins lpair lweight; do
    python3 scripts/contact_files.py pack "$n" --kind "$k"
    python3 scripts/contact_files.py unpack "$n" --kind "$k"
    cmp "build/$k$n.raw" "build/$k$n.audit"
done
