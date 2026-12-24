#!/usr/bin/env bash
# Build the generators into DIR (default: .build here). The emulator gets a hook on every RAM write.
set -euo pipefail
cd "$(dirname "$0")"; D=${1:-.build}; mkdir -p "$D"
{ echo '#include "'"$PWD"'/../../../emu/nes.h"'; echo 'void rec_w(int a, int v);'
  sed -e '/^#include "nes.h"/d' -e 's/if (nes_wr) nes_wr\[a & 0x7FF\] = 1;/rec_w(a \& 0x7FF, val);/' ../../../emu/nes.c; } > "$D/nesr.c"
grep -q 'rec_w(a & 0x7FF, val);' "$D/nesr.c"
cc -O2 -o "$D/area" area.c "$D/nesr.c"
[ -f loader.c ] && cc -O2 -o "$D/loader" loader.c "$D/nesr.c" || true
[ -f walk.c ] && cc -O2 -o "$D/walk" walk.c "$D/nesr.c" || true
