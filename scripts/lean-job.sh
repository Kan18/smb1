#!/bin/bash
# The `lean` that build.sh gives to Lake: waits until fewer than LEAN_MAX_JOBS others compile.
[ "${1:-}" = --print-prefix ] && { echo "$LEAN_SHIM"; exit; }
case " $* " in *.lean*) ;; *) exec "$LEAN_REAL" "$@" ;; esac
while :; do
  for ((i = 0; i < ${LEAN_MAX_JOBS:-4}; i++)); do
    lock="$LEAN_JOBS_DIR/$i"
    if ln -s "$$" "$lock" 2>/dev/null; then exec "$LEAN_REAL" "$@"; fi   # the process number stays the same
    pid="$(readlink "$lock" 2>/dev/null)"
    [ -n "$pid" ] && ! kill -0 "$pid" 2>/dev/null && rm -f "$lock"
  done
  sleep 1
done
