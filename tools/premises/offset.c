// force MOVIE FRAME N: at the first column draw ($88B5) from FRAME on, $340 is set to v, for every v; then N more frames of the movie. Compare Mario and the screen with the untouched run.
#include "../../emu/nes.h"
#include "../../emu/paths.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static NES n,s0; static uint8_t T[100000]; static int len;
typedef struct{int x,y,l,e,lv,fc;} Q; static Q ref[2000];
static Q q(){ uint8_t*r=n.ram; Q a={r[0x6d]*256+r[0x86],r[0xb5]*256+r[0xce],r[0x71a]*256+r[0x71c],r[0xe],r[0x75f]*8+r[0x75c]+100*r[0x770],r[9]}; return a; }
static int hit; static void fr(int i,int v){ n.pad[0]=i<len?T[i]:0;n.pad[1]=0;n.polls=0;n.frame_done=0; unsigned fu=400000; while(!n.frame_done&&fu--){ if(v>=0&&!hit&&n.pc==0x88B5){ n.ram[0x340]=v; hit=1; } nes_step(&n); } n.frame++; }
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); len=fread(T,1,sizeof T,f); fclose(f); int F=atoi(v[2]),N=atoi(v[3]); nes_load_rom(ROM_FILE); nes_power(&n);nes_reset(&n); for(int i=0;i<F;i++) fr(i,-1); s0=n; for(int i=0;i<N;i++){ fr(F+i,-1); ref[i]=q(); }
 char k[256]; int dx[256],at[256]; for(int w=0;w<256;w++){ n=s0; hit=0; k[w]='='; dx[w]=0; at[w]=0; int fz=0,lastfc=-1; for(int i=0;i<N;i++){ fr(F+i,w); if(n.err){ k[w]='U'; break; } Q a=q(); if(a.fc==lastfc) fz++; else fz=0; lastfc=a.fc; if(fz>25&&n.ram[0x747]==0){ k[w]='H'; break; } if(k[w]=='='&&(a.x!=ref[i].x||a.y!=ref[i].y||a.l!=ref[i].l||a.e!=ref[i].e||a.lv!=ref[i].lv)){ k[w]='D'; at[w]=i; } if(k[w]=='D'&&abs(a.x-ref[i].x)>abs(dx[w])) dx[w]=a.x-ref[i].x; } }
 printf("%s f%d: = same, H hangs, U the emulator cannot follow, D differs\n",v[1],F); for(int w=0;w<256;w++){ if(w%16==0) printf("%02X ",w); putchar(k[w]); if(w%16==15) puts(""); }
 for(int w=0;w<256;w++) if(k[w]=='D') printf("%02X: from +%d, x off by %d; ",w,at[w],dx[w]); puts(""); }
