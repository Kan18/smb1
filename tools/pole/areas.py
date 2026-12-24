import sys
d=open(sys.argv[1],'rb').read()[16:16+0x8000]
R=lambda a:d[a-0x8000]
W=[R(0x9CB4+i) for i in range(8)]; 
off=[R(0x9CBC+i) for i in range(36)]
print('world offs',W); print('areas',[hex(x) for x in off])
H=[R(0x9D28+i) for i in range(4)]; EH=[R(0x9CE0+i) for i in range(4)]
print('H',H,'EH',EH)
row12={0:'hole_empty',1:'pulleyrope',2:'bridge_hi',3:'bridge_mid',4:'bridge_lo',5:'hole_water',6:'qblockrow_hi',7:'qblockrow_lo'}
row15={0:'endlessrope',1:'balanceroperope',2:'CASTLE',3:'STAIRS',4:'exitpipe',5:'flagballs'}
small={0:'q_powerup',1:'q_coin',2:'hiddencoin',3:'hidden1up',4:'brick_pu',5:'brick_vine',6:'brick_star',7:'brick_coins',8:'brick_1up',9:'waterpipe',10:'emptyblock',11:'jumpspring'}
big={1:'areastyle',2:'brickrow',3:'solidrow',4:'coinrow',5:'brickcol',6:'solidcol',7:'pipe'}
row13={0:'intropipe',1:'FLAGPOLE',2:'axe',3:'chain',4:'castlebridge',5:'warpzone',6:'scrollstop',7:'scrollstop',8:'frenzy cheep',9:'frenzy bullet+cheep',10:'frenzy STOP',11:'loopcmd'}
def decode(area):
    t=(area>>5)&3; n=area&31
    i=H[t]+n; a=R(0x9D2C+i)|R(0x9D4E+i)<<8
    j=EH[t]+n; e=R(0x9CE4+j)|R(0x9D06+j)<<8
    h=(R(a),R(a+1)); out=[]; p=a+2; page=0
    while R(p)!=0xFD:
        b0,b1=R(p),R(p+1); p+=2
        x=b0>>4; y=b0&15
        if b1&0x80: page+=1
        v=b1&0x7F
        if y==13 and not v&0x40:
            page=v&31; continue
        if y==15: s=row15.get(v>>4,'?')+' %d'%(v&15)
        elif y==14: s=('style bg/terrain %02x'%v) if not v&0x40 else 'fgscenery %02x'%v
        elif y==13: s=row13.get(v&0x3f,'?')
        elif y==12: s=row12[v>>4]+' %d'%(v&15)
        elif v>>4==0: s='row %d '%y+small.get(v&15,'?')
        else: s='row %d %s %d'%(y,big[v>>4],v&15)
        out.append((page*16+x,s))
    en=[]; q=e; page=0
    while R(q)!=0xFF:
        b0,b1=R(q),R(q+1); y=b0&15
        if y==15: page=b1&63; q+=2; continue
        if b1&0x80: page+=1
        if y==14: en.append((page*16+(b0>>4),'pointer area %02x world %d page %d'%(b1&0x7f,R(q+2)>>5,R(q+2)&31))); q+=3; continue
        en.append((page*16+(b0>>4),'row %d id %02x%s'%(y,b1&0x3F,' hard' if b1&0x40 else ''))); q+=2
    return h,a,e,out,en
seen={}
for w in range(8):
    end=W[w+1] if w<7 else 36
    for k,x in enumerate(off[W[w]:end]):
        h,a,e,o,en=decode(x)
        f=[c for c,s in o if s=='FLAGPOLE']
        if f:
            key=x&0x7f
            seen.setdefault(key,[]).append((w+1,k+1))
for key,ws in seen.items():
    h,a,e,o,en=decode(key)
    f=[c for c,s in o if s=='FLAGPOLE'][0]
    print('\nAREA %02x worlds/index %s  data $%04X enemies $%04X header %02x %02x pole col %d (page %x col %x) px %d'%(key,ws,a,e,h[0],h[1],f,f>>4,f&15,f*16))
    print('  objs:', '; '.join('%d(%+d) %s'%(c,c-f,s) for c,s in o if c>=f-40 or s.startswith('style')and False))
    print('  terrain before:',[ (c,s) for c,s in o if 'style' in s][-1:])
    print('  enemies:', '; '.join('%d(%+d) %s'%(c,c-f,s) for c,s in en if c>=f-34))
print('\n==== all pointers / other areas with a pole')
for x in list(range(0,3))+list(range(0x20,0x36))+list(range(0x40,0x43))+list(range(0x60,0x66)):
    h,a,e,o,en=decode(x)
    f=[c for c,s in o if s=='FLAGPOLE']
    pts=[(c,s) for c,s in en if 'pointer' in s]
    print('%02x hdr %02x %02x pole %s ptrs %s'%(x,h[0],h[1],f,pts))
