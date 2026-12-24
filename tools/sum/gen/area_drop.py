# area_drop.py IN OUT VALUES : a copy of an area's data file in which none of VALUES (hex, comma separated) is allowed in
# the block buffer ($500-$69F) or in its two scratch copies ($3E8/$3E9). Used for the part of 1-1 before the level loader
# has drawn the enterable pipe, whose top is the tiles $10 and $11. Nothing else changes.
import sys
src, dst, vals = sys.argv[1], sys.argv[2], {int(v, 16) for v in sys.argv[3].split(',')}
def rng(l):
    l = sorted(l); o = []; i = 0
    while i < len(l):
        j = i
        while j + 1 < len(l) and l[j+1] == l[j] + 1: j += 1
        o.append('%x' % l[i] if i == j else '%x-%x' % (l[i], l[j])); i = j + 1
    return ' '.join(o)
def parse(ws):
    s = set()
    for w in ws:
        lo, _, hi = w.partition('-'); s |= set(range(int(lo, 16), int(hi or lo, 16) + 1))
    return s
want = set(range(0x500, 0x6A0)) | {0x3E8, 0x3E9}; seen = set(); out = []
for l in open(src).read().split('\n'):
    w = l.split()
    if len(w) > 2 and w[0] == 'global' and int(w[1], 16) in want:
        if w[2] == 'top': sys.exit('no bound for %s' % w[1])
        a = int(w[1], 16); seen.add(a); l = 'global %x %s' % (a, rng(parse(w[2:]) - vals))
    out.append(l)
if want - seen: sys.exit('no global line for %s' % rng(want - seen))
open(dst, 'w').write('\n'.join(out))
