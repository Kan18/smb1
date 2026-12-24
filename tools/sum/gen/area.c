// The values every RAM byte takes during play in one area, and the tuples of the relations' cells, over runs that start
// from the recorded run's states there and go on with mutated or random input.
//   area scan TAS                         where the recorded run plays, by world, level and the area's object list ($E7)
//   area SEED FRAMES WORLD LEVEL LIST TAS OUT   writes OUT.bin (seen in a frame, seen at $80E4) and OUT.tup
// TAS is one pad byte per frame. Build with build.sh.
#include "../../../emu/nes.h"
#include "../../../emu/paths.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint8_t W[0x800][256], E[0x800][256]; static int on, Wd, Lv, Ar; static NES n;
void rec_w(int a, int v){ if(on) W[a][v]=1; }
static int play(void){ return n.ram[0x770]==1&&n.ram[0x772]==3&&n.ram[0x75F]==Wd&&n.ram[0x75C]==Lv&&(n.ram[0xe8]<<8|n.ram[0xe7])==Ar; }
static long ent;
#define NT 4
static unsigned char T[NT][20000][40]; static int nT[NT];
static void add(int k,const int*c,int nc){ unsigned char b[40]; for(int i=0;i<nc;i++) b[i]=n.ram[c[i]];
 for(int j=0;j<nT[k];j++) if(!memcmp(T[k][j],b,nc)) return; if(nT[k]<20000) memcpy(T[k][nT[k]++],b,nc); }
// 0: sprite offsets, 1: the enemy list's cursor, 2: the level loader (the order `loader.c` reads), 3: the tune's part
static const int SH[]={0x6e0,0x6e1,0x6e2,0x6e3,0x6e4,0x6e5,0x6e6,0x6e7,0x6e8,0x6e9,0x6ea,0x6eb,0x6ec,0x6ed,0x6ee,0x6ef,0x6f0,0x6f1,0x6f2};
static const int EN[]={0x74e,0xe9,0xea,0xe7,0xe8,0x739,0x73b,0x73a};
static const int LP[]={0xe7,0xe8,0x6a0,0x725,0x726,0x727,0x728,0x72a,0x72b,0x72c,0x72d,0x72e,0x72f,0x730,0x731,0x732,0x734,0x741,0x742,0x743,0x74e,0x75d,0x75f,0x760,0x71f};
static const int MU[]={0x7c7,0xfb,0xf4};
static const int NC[NT]={19,8,25,3}; static const int *CS[NT]={SH,EN,LP,MU};
static void frame(int p){ n.pad[0]=p;n.pad[1]=0;n.polls=0;n.frame_done=0; unsigned fuel=100000;
 while(!n.frame_done&&fuel--){ nes_step(&n);
  if(n.pc==0x80E4){ on=play(); if(on){ ent++; for(int k=0;k<NT;k++) add(k,CS[k],NC[k]); for(int i=0;i<0x800;i++){ W[i][n.ram[i]]=1; E[i][n.ram[i]]=1; } } }
  if(n.pc==0x8178) on=0; }
 n.frame++; }
static uint8_t tas[40000]; static NES snap[400]; static int at_[400], ns;
int main(int c,char**v){
 if(nes_load_rom(ROM_FILE)){ fprintf(stderr,"no ROM\n"); return 1; }
 int scan=!strcmp(v[1],"scan"); FILE*f=fopen(scan?v[2]:v[6],"rb"); if(!f){ fprintf(stderr,"no TAS\n"); return 1; }
 int len=fread(tas,1,sizeof tas,f); fclose(f);
 nes_power(&n);nes_reset(&n);
 if(scan){ int pw=-1,pl=-1,pa=-1,st=0,was=0;
  for(int i=0;i<len&&!n.err;i++){ frame(tas[i]); int is=n.ram[0x770]==1&&n.ram[0x772]==3;
   int li=n.ram[0xe8]<<8|n.ram[0xe7];
   if(is&&(!was||n.ram[0x75F]!=pw||n.ram[0x75C]!=pl||li!=pa)){ if(was) printf("  to %d\n",i-1); pw=n.ram[0x75F];pl=n.ram[0x75C];pa=li;st=i;
     printf("world %d level %d list %04x type %d enemies %02x%02x from %d",pw,pl,li,n.ram[0x74E],n.ram[0xea],n.ram[0xe9],i); }
   else if(!is&&was) printf(" to %d\n",i-1);
   was=is; }
  printf("\n"); return 0; }
 int seed=atoi(v[1]); long N=atol(v[2]); Wd=atoi(v[3]); Lv=atoi(v[4]); Ar=strtol(v[5],0,16); srand(seed*7919+1);
 int seen=0; for(int i=0;i<len&&!n.err;i++){ if(play()&&ns<400&&seen++%6==0){ at_[ns]=i; snap[ns++]=n; } frame(tas[i]); }
 if(!ns){ fprintf(stderr,"the recorded run never plays there\n"); return 1; }
 long fr=0; while(fr<N){ int k=rand()%ns; n=snap[k]; int at=at_[k], mode=rand()%4, p=0, left=0, away=0; int dir=rand()%10<7?0x80:0x40;
  int ln=200+rand()%1500;
  if(rand()%3==0){ int q=rand()%3; n.ram[0x756]=q; n.ram[0x754]=q?0:1; } if(rand()%6==0) n.ram[0x79F]=0x23;
  if(rand()%5==0){ n.ram[0x77A]=1; n.ram[0x761]=rand()%3; } if(rand()%30==0&&n.ram[0x77A]) n.ram[0x753]=1;
  for(int i=0;i<ln&&!n.err;i++,fr++,at++){
   if(mode==0&&at<len){ p=tas[at]; if(rand()%100<4) p^=1<<(rand()%8); }
   else { if(left--<=0){ left=1+rand()%30; p=(rand()%10<8?dir:(rand()%2?0:dir^0xC0))|(rand()%10<6?2:0)|(rand()%2)|(rand()%12==0?0x20:0)|(rand()%25==0?4:0); if(rand()%40==0) p|=8; if(rand()%50==0) dir^=0xC0; } }
   frame(p); if(n.ram[0x75F]!=Wd||n.ram[0x75C]!=Lv) break; away=(n.ram[0xe8]<<8|n.ram[0xe7])==Ar?0:away+1; if(away>400) break; } }
 char nm[256]; sprintf(nm,"%s.bin",v[7]); f=fopen(nm,"wb"); fwrite(W,1,sizeof W,f); fwrite(E,1,sizeof E,f); fclose(f);
 sprintf(nm,"%s.tup",v[7]); f=fopen(nm,"w"); for(int k=0;k<NT;k++) for(int j=0;j<nT[k];j++){ fprintf(f,"%d",k); for(int i=0;i<NC[k];i++) fprintf(f," %x",T[k][j][i]); fprintf(f,"\n"); } fclose(f);
 printf("seed %d frames %ld entries %ld starts %d tuples %d %d %d %d\n",seed,fr,ent,ns,nT[0],nT[1],nT[2],nT[3]); }
