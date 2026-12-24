// gain MOVIE.bin: for every level, the least number of frames s that would have to be saved before the grab / the pipe for the next level to start a rule earlier, and the most that could be lost.
#include "../../emu/nes.h"
#include "../../emu/paths.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static NES n,g0; static uint8_t T[100000]; static int len;
static void fr(int p){ n.pad[0]=p;n.pad[1]=0;n.polls=0;n.frame_done=0; unsigned fu=400000; while(!n.frame_done&&fu--) nes_step(&n); n.frame++; }
#define LV (n.ram[0x75f]*8+n.ram[0x75c])
static int playing(){ uint8_t*r=n.ram; return r[0x770]==1&&r[0x772]==3&&(r[0xe]==7||r[0xe]==8); }
static int shifted(int s,int at,int L,int cap){ n=g0; int t=n.ram[0x77f]+s+21*4,w=t/21-4; n.ram[0x77f]=t%21; if(w) for(int k=0x795;k<=0x7a2;k++) if(n.ram[k]) n.ram[k]+=w;
  int g=n.ram[0x787]+s; if(g<0) g=0; while(g>24){ g-=24; int d=n.ram[0x7fa]+1; if(d>9){d=0;n.ram[0x7f9]++;} n.ram[0x7fa]=d; } n.ram[0x787]=g;
  for(int i=at;i<at+cap&&i<len;i++){ fr(T[i]); if((int)LV!=L&&playing()) return i+1-s; } return -1; }
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); len=fread(T,1,sizeof T,f); fclose(f); nes_load_rom(ROM_FILE); nes_power(&n);nes_reset(&n);
 int pe=0,L=0,have=0,at=0,gx=0,gy=0,ge=0,tm=0;
 for(int i=0;i<len;i++){ int l0=LV; NES b=n; fr(T[i]); uint8_t*r=n.ram; int e=r[0xe];
  if(r[0x770]==1&&r[0x772]==3&&e!=pe&&pe==8&&(e==4||e==5||e==3||e==2)){ g0=n; at=i+1; have=1; L=l0; ge=e; gx=r[0x6d]*256+r[0x86]; gy=r[0xce]; tm=r[0x7f8]*100+r[0x7f9]*10+r[0x7fa]; }
  if(r[0x770]==1&&r[0x772]==3) pe=e;
  if(have&&(int)LV!=L&&playing()){ NES keep=n; int base=i+1; int a=0,z=0,fw=0; for(int s=1;s<=60&&!a;s++){ int q=shifted(s,at,L,4000); if(q>0&&q<=base-10) a=s; if(q>=base+30&&!fw) fw=s; }
     for(int s=1;s<=30&&!z;s++){ int q=shifted(-s,at,L,4000); if(q>0&&q>=base+10) z=s; }
     printf("W%d-%d: %s f%d x%d y%02x timer %d -> next play f%d  gain %d  first loss %d%s\n",L/8+1,L%8+1,ge==3?"pipe":ge==2?"side":"grab",at,gx,gy,tm,base,a,z,fw?"  (fireworks for some of the smaller savings)":""); fflush(stdout); n=keep; have=0; } }
}
