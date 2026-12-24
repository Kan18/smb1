#!/usr/bin/env python3
"""Write Smb.Tas.tasInputs as one pad byte per frame: the movie bytes of lean/Smb/Data/Tas.lean
(`tasHex`) without the first idle frame, as `tasInputs := movieInputs.drop 1` does.
    tasbin.py OUT"""
import re, sys
src = open(__file__.rsplit('/', 3)[0] + '/lean/Smb/Data/Tas.lean').read()
hexs = ''.join(re.findall(r'"([0-9A-Fa-f]*)"', src))
movie = bytes.fromhex(hexs)
assert len(movie) == 17868, len(movie)
open(sys.argv[1], 'wb').write(movie[1:])
print(f"{len(movie) - 1} inputs written to {sys.argv[1]}")
