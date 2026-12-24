"""area_foes.py IN OUT: the text of 1-1's surface behind the exit pipe (lean/Smb/Level/Surface/Late.lean), made from last.cfg.
As `last`, Mario may touch the flagpole, but the star flag's task $746 is still 0. (From near.cfg the area would not be closed: nothing else in it
keeps him off the pole.) The enemy list is at its end mark ($739 = 29), and nothing waits in the frenzy buffer or its queue ($6CB, $6CD).
Slots 0 to 4 are empty or hold a goomba (6) or the star flag ($31); slot 5 may hold a power-up ($2E), the flagpole's flag ($30) or the star flag.
Nothing is said of speeds: they pass through other values inside a frame. Two sets are wider than that, because the area is not closed without it:
- kinds 0 and 1, in every slot. ChkToStunEnemies ($E01B) turns kind A into A & 1 for some A. KillEnemyAboveBlock comes there with A = the goomba's
  x on the screen, so a goomba killed by a bumped block near the left edge can get kind 0 or 1 (its state then has bit 5: defeated). And the drawing
  routine ($E87D) can erase a slot whose turn goes on, so an empty slot can get such a kind.
- state $82 in slots 0 to 4: the check lets him kick a shell in a slot that was erased just before. The slot is empty then.
"""
import re,sys
t=open(sys.argv[1]).read()
new={'739':'1d','73a':'b','73b':'0-1','6cb':'0','6cd':'0','746':'0','1b':'0-1 2e 30-31'}
for k in range(5): new['%x'%(0x16+k)]='0-1 6 31'; new['%x'%(0x1e+k)]='0-5 20-27 82'
add=[]
for a,v in new.items():
    t,n=re.subn(r'(?m)^global %s .*$'%a,'global %s %s'%(a,v),t)
    if not n: add.append('global %s %s'%(a,v))
i=t.rindex('\nglobal ')+1
t=t[:i]+'\n'.join(add)+'\n'+t[i:]
if 'pin 746 746' not in t: t=t.replace('pin 770 770','pin 746 746\npin 770 770')
t=t.replace('pin 16 1b','pin 16 1b\npin 1e 22')
open(sys.argv[2],'w').write(t)
