#include "../../emu/nes.h"
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static NES n;
static int call(int pc,int lim){ n.ctrl=0;n.nmi_line=n.nmi_pending=n.nmi_polled=0; n.s=0xF9; int r=0x9FFF; /* sentinel return */
 n.ram[0x1FA]=(0xAF92-1)&255; n.ram[0x1FB]=(0xAF92-1)>>8; n.pc=pc; int f=lim; while(!(n.pc==0xAF92&&n.s==0xFB)&&f--) nes_step(&n); return f>0&&!n.err; }
int main(int c,char**v){ nes_load_rom(v[1]); nes_power(&n); nes_reset(&n);
 for(int i=0;i<400;i++){ n.frame_done=0; unsigned f=100000; while(!n.frame_done&&f--) nes_step(&n); n.frame++; }
 for(int k=2;k+4<c;k+=5){ int area=strtol(v[k],0,16),w=atoi(v[k+1]),l=atoi(v[k+2]),page=atoi(v[k+3]),pole=atoi(v[k+4]);
  memset(n.ram,0,0x800); n.ram[0x750]=area; n.ram[0x75F]=w; n.ram[0x75C]=l; n.ram[0x760]=(w==0||w==1||w==3||w==6)&&l>=1?l+1:l; n.ram[0x725]=page; n.ram[0x728]=page; n.ram[0x6A0]=(page&1)<<4; n.ram[0x730]=n.ram[0x731]=n.ram[0x732]=0xFF; n.ram[0x71F]=0;
  if(!call(0x9C22,100000)&&0) return 1;
  printf("AREA %02x w%d l%d from page %d pole %d type %d\n",area,w+1,l+1,page,pole,n.ram[0x74E]);
  static unsigned char m[13][512]; memset(m,0,sizeof m); int col=page*16; int fl=0,st=0;
  for(int q=0;q<4*(pole+20-page*16);q++){ int t=n.ram[0x71F]; if(!t)t=8; int cc=n.ram[0x725]*16+n.ram[0x726]; int b5=n.ram[0x14]; int e0=n.ram[0x16]==0x31;
   n.ram[0x773]=0;n.ram[0x340]=0; for(int s=0;s<5;s++) n.ram[0x0F + s]=0; unsigned char o[5]; memcpy(o,n.ram+0x0F,5); if(!call(0x92B0,200000)){printf("stuck q %d\n",q);break;}
   if(t==8||t==4){ int b=0x500+(cc%32<16?0:0xD0)+cc%16; for(int r=0;r<13;r++) m[r][cc]=n.ram[b+16*r]; }
   for(int s=0;s<5;s++) if(n.ram[0x0F + s]&&cc>=pole-46) printf("  col %d (%+d): loader puts id %02x in slot %d, x %02x%02x y %02x\n",cc,cc-pole,n.ram[0x16 + s],s,n.ram[0x6E + s],n.ram[0x87 + s],n.ram[0xCF + s]);
   if(n.ram[0x14]!=b5) printf("  call %d col %d: slot 5 id %02x x %02x%02x y %02x\n",q,cc,n.ram[0x1B],n.ram[0x73],n.ram[0x8C],n.ram[0xD4]);
   for(int s=0;s<5;s++) if(n.ram[0x16+s]==0x31&&!st){ st=1; printf("  call %d col %d: star flag slot %d x %02x%02x\n",q,cc,s,n.ram[0x6E + s],n.ram[0x87 + s]); } }
  int a=pole-46; if(a<page*16)a=page*16; printf("      "); for(int x=a;x<pole+20;x++) printf("%3d",x%100); printf("\n");
  for(int r=0;r<13;r++){ printf("  r%2d ",r); for(int x=a;x<pole+20;x++) if(m[r][x]) printf(" %02x",m[r][x]); else printf("  ."); printf("\n"); } } }
