import re,sys
GIFT={0x55,0x57,0x59,0x5A,0x5C,0x5E,0x60,0xC1}
HIT=set(range(0x51,0x5F))|{0x5F,0x60,0xC0,0xC1,0xC4}
blocks=[b.split('\n') for b in sys.stdin.read().split('AREA ')[1:]]
for b in blocks:
    h=b[0]; pole=int(re.search(r'pole (\d+)',h)[1]); page=int(re.search(r'page (\d+)',h)[1])
    rows=[l for l in b if re.match(r'  r *\d+ ',l)]
    a=max(pole-46,page*16); m={}
    for r,l in enumerate(rows):
        body=l[6:]; n=len(body)//3
        for i in range(n):
            t=body[3*i:3*i+3].strip()
            if t!='.': m[(a+i,r)]=int(t,16)
    def col(c): 
        s=[(r,m[(c,r)]) for r in range(11) if (c,r) in m]
        return s
    st=[]
    for d in range(-18,-6):
        s=col(pole+d); 
        fl='' if (pole+d,11) in m else '_'
        st.append((str(11-min(r for r,_ in s)) if s else '0')+fl)
    hits=[(c-pole,r,'%02x'%t) for (c,r),t in sorted(m.items()) if t in HIT and t!=0x54 and r<11 and c<=pole+6]
    g=[x for x in hits if int(x[2],16) in GIFT]
    # alias: cells of columns pole-2..pole+7 rows 0..10 which 32 columns before hold something
    al=[(c-pole,r,'%02x'%m[(c-32,r)]) for c in range(pole-10,pole+16) for r in range(11) if (c-32,r) in m]
    brk=[c-pole for (c,r),t in m.items() if t==0x52 and r==10]
    print(h.strip()); print('   px %d = $%X, col mod 32 = %d, nibble %d, buffer top $%03X | heights -18..-7:'%(16*pole,16*pole,pole%32,pole%16,0x500+(pole%32 if pole%32<16 else 0xD0+pole%16)),' '.join(st),'| bricks',brk)
    print('   hittable',hits); print('   gifts from -22:',[x for x in g if x[0]>=-22]); print('   aliased under -10..+15:',al)
