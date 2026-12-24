# area_pipe.py IN OUT CELL=V[,V...] ... [strip=CELL,CELL...] : a copy of an area's data file IN (made by area.py) in which
# the block-buffer values named on the command line are allowed only in the cells named with them.
#   area.py gives every block-buffer cell ($500-$69F) the union of the tiles seen anywhere (its lines 86 and 99). Here each
#   value V that appears in some CELL=... argument is removed from every other block-buffer cell's `global` line.
#   Example (1-1's enterable pipe, columns 57/58, top row 7; buffer columns 25/26, so cells $5D0+$70+9 and +10):
#     area_pipe.py tools/sum/earlypipe.cfg tools/sum/earlypipe2.cfg 649=10 64a=11 strip=3e8,3e9
#   strip=CELLS also removes those values from the named cells outside the buffer: cells that hold a copy of a buffer
#   cell, such as Block_Metatile ($3E8/$3E9), which BlockObjMT_Updater ($BEF4) writes back into the buffer.
# Nothing else changes: relations, hints and every other cell's set are copied as they are.
import sys
src, dst = sys.argv[1], sys.argv[2]
own = {}; strip = set()
for a in sys.argv[3:]:
    c, vs = a.split('=')
    if c == 'strip': strip = {int(v, 16) for v in vs.split(',')}; continue
    own[int(c, 16)] = {int(v, 16) for v in vs.split(',')}
vals = set().union(*own.values())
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
out = []; seen = set()
for l in open(src).read().split('\n'):
    w = l.split()
    if len(w) > 2 and w[0] == 'global' and w[2] != 'top' and int(w[1], 16) in strip:
        l = 'global %x %s' % (int(w[1], 16), rng(parse(w[2:]) - vals)); seen.add(int(w[1], 16))
    elif len(w) > 2 and w[0] == 'global' and w[2] != 'top' and 0x500 <= int(w[1], 16) < 0x6a0:
        a = int(w[1], 16); s = parse(w[2:]); seen.add(a)
        keep = own.get(a, set())
        missing = keep - s
        if missing: sys.exit('cell %x: %s not in its set in %s' % (a, rng(missing), src))
        s = {v for v in s if v not in vals or v in keep}
        l = 'global %x %s' % (a, rng(s))
    out.append(l)
if (set(own) | strip) - seen: sys.exit('no global line for %s' % rng((set(own) | strip) - seen))
open(dst, 'w').write('\n'.join(out))
