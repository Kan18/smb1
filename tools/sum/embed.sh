#!/usr/bin/env bash
# Copy a region file into a Lean string. usage: tools/sum/embed.sh play Play Bounds boundsText
set -euo pipefail
cd "$(dirname "$0")/../.."
mkdir -p "lean/Smb/Level/$2"
{ printf '/-!\n# `tools/sum/%s.cfg`, as a string\n\nMade by `tools/sum/embed.sh %s`.\n-/\nnamespace Smb.Level.%s\n\ndef %s : String := "' "$1" "$*" "$2${5:+.$5}" "$4"
  cat "tools/sum/$1.cfg"; printf '"\n\nend Smb.Level.%s\n' "$2${5:+.$5}"; } > "lean/Smb/Level/$2/$3Data.lean"
