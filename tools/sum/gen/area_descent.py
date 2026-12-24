"""area_descent.py IN OUT: the text of 1-1's main area while Mario goes down the bonus pipe ($0E = 3), made from near.cfg.
$0E is 3 and the count $6DE is 0 to $30. The spec is the level's own, so the `event` line goes.
The area pointer is the room's ($750 = $C2, $751 = 0), the entrance flag $752 is 0 or, once the count is over, 1; the player who
is not on has no part ($760 = 0), and the game timer shows at least 100 ($7F8 is 1 to 9; it does not run while $0E < 8).
The last three slots for small objects ($30 to $32; the others are 0 in near.cfg) hold a coin's state, 0 to $2F, never a
hammer's (bit 7), which would hurt him: PlayerHammerCollision ($D7C4) does not look at $0E. The state is $30 for a moment
($BBAC) before it is cleared, so that is a relation, the last one.
`extra` lines on the command line, CELL=SET, replace or add a cell's set."""
import sys
new={0x0e:'3',0x6de:'0-30',0x750:'c2',0x751:'0',0x752:'0-1',0x759:'0',0x760:'0',0x7f8:'1-9',0x30:'0-30',0x31:'0-30',0x32:'0-30'}
for w in sys.argv[3:]:
    a,v=w.split('='); new[int(a,16)]=v.replace(',',' ')
out=[]; done=set()
for line in open(sys.argv[1]):
    if line.startswith('event '): continue
    if line.startswith('global '):
        a=int(line.split()[1],16)
        if a in new: line='global %x %s\n'%(a,new[a]); done.add(a)
    out.append(line)
for a in sorted(new):
    if a not in done: out.append('global %x %s\n'%(a,new[a]))
top=max(int(l.split()[1]) for l in out if l.startswith('rel '))+1
coin=','.join('%x'%v for v in range(0x30))
at=max(i for i,l in enumerate(out) if l.startswith('rel '))
out.insert(at+1,'rel %d 30=%s 31=%s 32=%s\n'%(top,coin,coin,coin))
open(sys.argv[2],'w').writelines(l for l in out if not l.endswith(' *\n'))
