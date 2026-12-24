#!/usr/bin/env python3
"""An fm2 movie as one pad byte per frame, without the first idle frame (as tasbin.py does for the warps movie).
    movie.py MOVIE.fm2 OUT"""
import sys
out = bytearray()
for line in open(sys.argv[1], errors='replace'):
    if line.startswith('|'):
        v = 0
        for ch in line.split('|')[2]:
            v = v * 2 + (ch not in '. ')
        out.append(v)
open(sys.argv[2], 'wb').write(bytes(out[1:]))
print(len(out) - 1, 'inputs')
