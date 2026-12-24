"""Writes lean/Smb/Level/Surface/MapData.lean's table from the output of `mapstates ROM` (mapstates.c): one row for each state,
with the cells that change. usage: mapstates.py OUTPUT > rows"""
import sys
C=[0xe7,0xe8,0x6a0,0x71f,0x725,0x726,0x727,0x728,0x72a,0x72b,0x72c,0x72d,0x72e,0x72f,0x730,0x731,0x732,0x734,0x741,0x742,0x743,0x74e,0x75f,0x760]
V=[0x6a0,0x71f,0x725,0x726,0x72b,0x72c,0x72f,0x732,0x734]
rows=[l.split()[2:] for l in open(sys.argv[1]) if l[0]=='s']
for a in C:
    if a not in V: assert len({r[C.index(a)] for r in rows})==1
out=['['+', '.join(r[C.index(a)] for a in V)+']' for r in rows]
print('def rows : List (List UInt8) := [')
for i in range(0,len(out),4): print('  '+', '.join(out[i:i+4])+(',' if i+4<len(out) else ']'))
