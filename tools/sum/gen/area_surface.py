"""area_surface.py IN OUT: an area text of 1-1's main area for the walk to the flagpole (lean/Smb/Level/Surface).
Narrowed as area_narrow.py does it, but $0E may be 3: he may go down the pipe, which ends the walk. From main.cfg, the text in which
the pole may be loaded, $0E is never 4 or 5 and he never climbs either, and the star flag's task $746 stays 0: the check has to show
that he does not touch the pole."""
import re,sys,os
sys.argv=[sys.argv[0]]+sys.argv[1:]
here=os.path.dirname(os.path.abspath(__file__))
src=open(sys.argv[1]).read(); tmp=sys.argv[2]+'.tmp'
if 'leave B2FD' in src:
    src=re.sub(r'(?m)^leave.*\n','',src)
    src=re.sub(r'(?m)^global 1d .*$','global 1d 0-2',src)
    src=src.replace('pin 770 770','global 746 0\npin 746 746\npin 770 770')
open(tmp,'w').write(src)
import subprocess
subprocess.check_call([sys.executable,here+'/area_narrow.py',tmp,sys.argv[2]])
os.remove(tmp)
t=open(sys.argv[2]).read()
t=re.sub(r'(?m)^global e .*$','global e 3 6 8-c',t)
open(sys.argv[2],'w').write(t)
# The area pointer: the first item of 1-1's enemy list makes $750 $C2 while the level begins. $751 and $760 are 0 from the start of play.
# $762 is the halfway page of the player who is not on.
t=open(sys.argv[2]).read()
for a,v in (('750','c2'),('751','0'),('760','0'),('762','0 5')):
    t=re.sub(r'(?m)^global %s .*$'%a,'global %s %s'%(a,v),t)
open(sys.argv[2],'w').write(t)
