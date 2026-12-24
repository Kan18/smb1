"""area_last.py IN OUT: the text of 1-1's surface at the end of the level (lean/Smb/Level/Surface/Last.lean), made from near.cfg.
Mario may touch the flagpole, slide down and walk to the castle: $0E is 3 to 6 or 8 to C, $1D is 0 to 3, and nothing is said of the
star flag's task $746. The rest is near.cfg's: no sideways pipe, the area pointer $750 is $C2, and so on."""
import re,sys
t=open(sys.argv[1]).read()
t=re.sub(r'(?m)^global e .*$','global e 3-6 8-c',t)
t=re.sub(r'(?m)^global 1d .*$','global 1d 0-3',t)
t=re.sub(r'(?m)^(global 746 .*|pin 746 746)\n','',t)
open(sys.argv[2],'w').write(t)
