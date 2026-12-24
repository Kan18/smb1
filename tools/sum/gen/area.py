# area.py DIR WORLD LEVEL [GROWN.g ...] : an area's data file, from what `area` and `loader` wrote in DIR
#   DIR/w*.bin, DIR/w*.tup   values and tuples seen in play (area.c)
#   DIR/loader.txt           the level loader's states (loader.c)
#   DIR/add.txt              optional: values a check asked for
#   DIR/ext.txt              optional: the loader's write list, the `rootw` line of its own check
#   GROWN.g                  bounds a solver run saved (`saveg`); they are joined in
# Nothing here is about one level. The relations are: 0 the enemy list's cursor, 1 the sprite offsets, 2 the tune's
# part, 3 the level loader, 4 the sixth slot's flag, 5 the upload buffers, 6 the player's speed.
import sys, glob, os
D, WORLD, LEVEL = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
ROM = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../Super Mario Bros. (World).nes'), 'rb').read()[16:]
R = lambda a: ROM[a - 0x8000]
def rng(l):
    l = sorted(l); o = []; i = 0
    while i < len(l):
        j = i
        while j + 1 < len(l) and l[j+1] == l[j] + 1: j += 1
        o.append('%x' % l[i] if i == j else '%x-%x' % (l[i], l[j])); i = j + 1
    return ' '.join(o)
com = lambda l: ','.join('%x' % v for v in sorted(l))
W = bytearray(0x80000)
for f in glob.glob(D + '/w*.bin'):
    b = open(f, 'rb').read()
    for k in range(0x80000):
        if b[k]: W[k] = 1
seen = lambda a: {v for v in range(256) if W[a*256+v]}
# values a check asked for (grow.py): DIR/add.txt, lines `cell value`
if os.path.exists(D + '/add.txt'):
    for l in open(D + '/add.txt'):
        c, v = (int(x, 16) for x in l.split()); W[c*256+v] = 1
T = {k: set() for k in '0123'}
for f in glob.glob(D + '/w*.tup'):
    for l in open(f):
        w = l.split()
        if w: T[w[0]].add(tuple(int(x, 16) for x in w[1:]))
SH = list(range(0x6e0, 0x6f3)); EN = [0x74e, 0xe9, 0xea, 0xe7, 0xe8, 0x739, 0x73b, 0x73a]
LP = [0xe7,0xe8,0x6a0,0x725,0x726,0x727,0x728,0x72a,0x72b,0x72c,0x72d,0x72e,0x72f,0x730,0x731,0x732,0x734,0x741,0x742,0x743,0x74e,0x75d,0x75f,0x760,0x71f]
out = []; g = {}; ix = LP.index
# the level's own numbers: where a frame may stop (DIR/stops.txt adds to the game's usual four; `leave` after an
# address marks one that leaves the level), and the end of the object list
stops = ['B2FD', 'B315', 'B218', '91D0']; leaves = []
if os.path.exists(D + '/stops.txt'):
    for l in open(D + '/stops.txt'):
        w = l.split()
        if w and w[0] not in stops: stops.append(w[0])
        if len(w) > 1 and w[1] == 'leave': leaves.append(w[0])
out += ['level %x %x' % (WORLD, LEVEL), 'stop ' + ' '.join(stops)] + (['leave ' + ' '.join(leaves)] if leaves else [])
# 0, 1
out += ['rel 0 ' + ' '.join('%x=%x' % x for x in zip(EN, r)) for r in sorted(T['1'])]
out += ['rel 1 ' + ' '.join('%x=%x' % x for x in zip(SH, r)) for r in sorted(T['0'])]
for i, a in enumerate(SH): g[a] = {r[i] for r in T['0']}
# 2: every part of every tune, from the ROM's table of headers
Y = [R(0xf90c + i) for i in range(1, 0x32)]
for a, o in ((0xf0,1),(0xf5,2),(0xf6,3),(0xf9,4),(0xf8,5),(0x7b0,6),(0x7c1,6)): g[a] = seen(a) | {R(0xf90c + o + y) for y in Y} | {0}
g[0x7c7] = set(range(0x33)); out.append('rel 2 7c7=' + com(range(0x32)))
# 3: the loader's states while the list lasts, then one row for each task after it
S3 = set(T['2']); DN = set()
for l in open(D + '/loader.txt'):
    w = l.split(); (S3 if w[0] == 's' else DN).add(tuple(map(int, w[1:])))
S3 -= DN
wide = {0x6a0: range(32), 0x725: range(256), 0x726: range(16)}
def row(vals): return 'rel 3 ' + ' '.join('%x=%s' % (a, com(vals[a])) for a in LP)
fin = {r[ix(0x72c)] for r in DN}
if len(fin) == 1:
    fin = fin.pop(); col = lambda r: 16 * r[ix(0x725)] + r[ix(0x726)]
    out.append('listend %x %x' % (fin, min(col(r) for r in S3 | DN if r[ix(0x72c)] == fin)))
for r in sorted(S3): out.append(row({a: ({0, 1} if a == 0x75d else {v}) for a, v in zip(LP, r)}))
for k in range(8):
    vals = {a: {r[ix(a)] for r in DN} for a in LP}
    vals.update({a: set(w) for a, w in wide.items()}); vals[0x75d] = {0, 1}; vals[0x71f] = {k}
    out.append(row(vals))
for a in LP: g[a] = {r[ix(a)] for r in S3 | DN} | set(wide.get(a, ())) | ({16} if a == 0x726 else set())
g[0x75d] = {0, 1}
# 4: the flag of the sixth slot is 2 only after the object that raises it
offs = sorted({r[ix(0x72c)] for r in S3 | DN}); two = sorted(seen(0x14) - {0, 1})
out.append('rel 4 72c=%s 14=%s' % (com(offs), com({0, 1} | set(two))))
# 6
speed = list(range(0x29)) + list(range(0xd8, 0x100)); out.append('rel 6 57=' + com(speed))
# within a frame the speed passes these before it is cut back to the relation's values
tight = {0x57: list(range(0x2e)) + list(range(0xd3, 0x100)), 0x700: range(0x2e), 0x701: (0, 1), 0x6ff: (0, 1, 2, 3, 0xfd, 0xfe, 0xff), 0x775: range(4)}
# the start of the handler, before the frame's region: it writes the copy of `$2001` (6 while it uploads, `$1E` after)
# and may flip bit 2 of the copy of `$2000`
g[0x779] = seen(0x779) | {0x06, 0x1e}
g[0x778] = seen(0x778) | {v ^ 4 for v in seen(0x778)}
# the bounds
tiles = set().union(*[seen(a) for a in range(0x500, 0x6a0)])
grown = {}
for f in sys.argv[4:]:
    for l in open(f):
        w = l.split()
        if w and w[0] == 'global': grown[int(w[1], 16)] = None if w[2] == 'top' else {int(x, 16) for x in w[2:]}
# the other player's level bytes: in the same level. A death then keeps the game in it (as `Area.Late` says).
fixed = {0x770: {1}, 0x772: {3}, 0x75f: {WORLD}, 0x75c: {LEVEL}, 0x766: {WORLD}, 0x763: {LEVEL}}
# cells that are pinned as a group hold the same set: the five enemy slots, their sprite offsets, the score slots
groups = [range(0x16, 0x1b), range(0x398, 0x39f), range(0x110, 0x116)]
joint = {a: set().union(*[seen(b) for b in gr]) for gr in groups for a in gr}
for a in range(0x800):
    if 0x140 <= a < 0x200 or a in (0x300, 0x340): continue
    v = set(tiles) if 0x500 <= a < 0x6a0 else joint[a] if a in joint else g.get(a, seen(a))
    if a in grown:
        if grown[a] is None: v = None
        else: v |= grown[a]
    if a in tight: v = set(tight[a])
    if a in fixed: v = fixed[a]
    if v is not None and len(v) <= (256 if a in g or a in tight else 64): out.append('global %x %s' % (a, rng(v)))
out += ['assume 300 0-34', 'assume 340 0-21', 'buf 5', 'extpre 340=0', 'extpost 340=0', 'extpost 773=6']
if os.path.exists(D + '/ext.txt'):
    # its own check starts at the call, so the list has the call's return address; a routine does not write that
    w = set()
    for x in open(D + '/ext.txt').read().split()[1:]:
        lo, _, hi = x.partition('-'); w |= set(range(int(lo, 16), int(hi or lo, 16) + 1))
    out.append('ext 92B0 92C7 3,4 ' + ' '.join(y if '-' in y else y + '-' + y for y in rng(w - {0x1f8, 0x1f9}).split()))
out += ['pin %x %x' % p for p in ((0x770,0x770),(0x772,0x772),(0x75f,0x75f),(0x75c,0x75c),(0xe7,0xea),(0x74e,0x74e),(0x7c7,0x7c7),
    (0x16,0x1b),(0x398,0x39e),(0x758,0x758),(0x710,0x710),(0xe,0xe),(0x110,0x115),(0x14,0x14),(0x500,0x69f),(0x57,0x57),
    (0x700,0x700),(0x701,0x701),(0x6ff,0x6ff),(0x775,0x775))]
print('\n'.join(out))
