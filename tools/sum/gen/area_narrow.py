"""area_narrow.py IN OUT: an area text narrowed for 1-1's main area, where the check of the frames past an injury or a power-up needs it.
No sideways pipe end ($1F, $6C) in the block buffer or in the two copies of a block's tile, so $0E is never 2; $0E is 6 or 8 to C;
$752 (other entrance), $762 and $767 (the other player's halfway page and area) and $75B (the halfway page, which
gets 5 far behind the pipe) stay 0. Two cells get a set
that had none: $757 (the game timer is to be set) stays 0, and $1FD holds the flags of the idle loop, $A5.
Nothing is said of $765, the coins of the player who is not on: after a death they may be any number."""
import re,sys
def ex(t):
    if '-' in t:
        a,b=t.split('-'); return range(int(a,16),int(b,16)+1)
    return [int(t,16)]
def comp(l):
    l=sorted(l); o=[]; i=0
    while i<len(l):
        j=i
        while j+1<len(l) and l[j+1]==l[j]+1: j+=1
        o.append('%x'%l[i] if i==j else '%x-%x'%(l[i],l[j])); i=j+1
    return ' '.join(o)
out=[]; n=0
for line in open(sys.argv[1]):
    m=re.match(r'^global (\S+) (.*)$',line)
    if m:
        a=int(m[1],16)
        if a==0x765: continue
        v=[x for t in m[2].split() for x in ex(t)]; w=v
        if 0x500<=a<=0x69f or 0x3e8<=a<=0x3e9: w=[x for x in v if x not in (0x1f,0x6c)]
        if a==0xe: w=[6,8,9,0xa,0xb,0xc]
        if a in (0x752,0x75b,0x762,0x767): w=[0]
        if w!=v: line='global %s %s\n'%(m[1],comp(w)); n+=1
    out.append(line)
out.append('global 757 0\nglobal 1fd a5\npin 757 757\npin 1fd 1fd\npin 75b 75b\n')
open(sys.argv[2],'w').writelines(out); print(n)
