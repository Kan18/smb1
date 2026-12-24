#!/bin/bash
# lake build, with at most LEAN_MAX_JOBS (4) compilers at work at once. Lake alone would start one for each core, and some files
# need several GB.     usage: scripts/build.sh Smb.Level.OneOneExact
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root/lean"
toolchain="$(lean --print-prefix)"; shim="$root/local/lean"
mkdir -p "$shim/bin" "$root/local/jobs"
# The toolchain once more, with lean-job.sh in the place of `lean`: Lake takes the compiler from there.
for x in "$toolchain"/*; do [ "$(basename "$x")" = bin ] || ln -sfn "$x" "$shim/"; done
for x in "$toolchain"/bin/*; do ln -sfn "$x" "$shim/bin/"; done
ln -sfn "$root/scripts/lean-job.sh" "$shim/bin/lean"
export LEAN_REAL="$toolchain/bin/lean" LEAN_SHIM="$shim" LEAN_JOBS_DIR="$root/local/jobs" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export LEAN="$shim/bin/lean" LAKE_OVERRIDE_LEAN=1
exec nice "$toolchain/bin/lake" build "$@"
