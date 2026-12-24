// Tests `early_way` (lean/Smb/Level/Play/EarlyWalk.lean) on the emulator: where the recorded run is first in normal control
// in 1-1 the start condition must hold, and from there Mario must stay in the envelope, in the recorded run and with
// mutated or random input.
//   walk SEED FRAMES TAS [DUMP]    DUMP gets RAM at the start and after each frame of the recorded run until control is lost
// TAS is one pad byte per frame. Build with build.sh.
#include "../../../emu/nes.h"
#include "../../../emu/paths.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static NES n, st; static uint8_t tas[40000];
void rec_w(int a, int v){ (void)a; (void)v; }
static void frame(int p){ n.pad[0]=p;n.pad[1]=0;n.polls=0;n.frame_done=0; unsigned f=100000; while(!n.frame_done&&f--) nes_step(&n); n.frame++; }
#define R(a) n.ram[a]
static int play(void){ return R(0x770)==1&&R(0x772)==3&&R(0x75F)==0&&R(0x75C)==0&&R(0xE7)==0x90&&R(0xE8)==0xA6; }
static int mn(int a,int b){ return a<b?a:b; } static int mx(int a,int b){ return a>b?a:b; }
static long limit(int m,int k){ return 559+304L*m+456L*k; }
static long dist(int m,int k){ return mn(40,limit(m,k)/256)*16; }
static long gain(int i,int m){ long g=256L*(mn(i,12)-m); for(int j=1;j<=m;j++) g+=dist(j,0); for(int k=1;k<=i-12;k++) g+=mx(256,dist(m,k)); return g; }
static long pace(void){ unsigned P=R(0x6D)<<8|R(0x86),L=R(0x71A)<<8|R(0x71C),D=(P-L)&0xFFFF; return (L+(D<0x8000&&D>=1?D:1))*256L+R(0x400); }
static int fw(int v){ return v<128?v:0; }
static const char*steer(void){ int L=R(0x71A)<<8|R(0x71C),E=R(0x71B)<<8|R(0x71D),v=R(0x9F),f=R(0x433),d=R(0x70A);
 if(R(0x70B)) return "size"; if(((L+255)&0xFFFF)!=E||R(0x3A1)) return "edge";
 if((((R(0x6D)<<8|R(0x86))-L+1)&0xFFFF)>0xF1) return "shown"; if(R(0x57)>0x28&&R(0x57)<0xD8) return "speed";
 if(!(d==0||d==0x28||d==0x60||d==0x70||d==0x90)||!(v>=0xF8||v<=3||(v==4&&f<0x80)||(v==5&&f<0x10&&d==0x90))) return "fall";
 if(R(0x1D)>2) return "state"; return 0; }
static int env(long base,int i){ int v=R(0x57),x=R(0x700); long c=mx(559,fw(v)*256+R(0x705)+(R(0x33)==1?0:152)); int mag=v<128?v:256-v;
 for(int m=0;m<=mn(i,12);m++) if(pace()<=base+gain(i,m)&&c<=limit(m,i>12?i-12:0)&&(fw(v)==0||R(0x45)==1)&&(i>=12||(mag<=2*i&&x<=2*i&&R(0x703)==0))) return 1;
 return 0; }
static int ahead(void){ int t=R(0x71F); return 16*(R(0x725)*16+R(0x726)+(t==0?0:t<=4?1:2))+R(0x73D); }
int main(int c,char**v){ if(c<4||nes_load_rom(ROM_FILE)) return 1;
 srand(atoi(v[1])); long N=atol(v[2]); FILE*f=fopen(v[3],"rb"); if(!f) return 1; int len=fread(tas,1,sizeof tas,f); fclose(f); FILE*o=c>4?fopen(v[4],"wb"):0;
 nes_power(&n); nes_reset(&n); int at=0; while(at<len&&!(play()&&R(0x0E)==8)) frame(tas[at++]);
 long base=pace(); int a0=ahead(); const char*e=steer();
 printf("first control after %d frames: position %.2f px, loader at %d, steer %s, envelope at 0 %s\n",at,base/256.0,a0,e?e:"ok",env(base,0)?"ok":"NO"); st=n;
 long bad=0,tot=0,runs=0; long slack=1<<30;
 for(;tot<N;runs++){ n=st; int t=at,i=0,left=0,p=0; int mode=runs?rand()%3:0; int ln=runs?100+rand()%800:100000;
  if(o&&!runs) fwrite(n.ram,1,0x800,o);
  for(;i<ln;){ if(mode==0) { p=tas[t]; if(runs&&rand()%100<3) p^=1<<(rand()%8); } else if(left--<=0){ left=1+rand()%25; p=(rand()%10<8?0x80:rand()%2?0x40:0)|(rand()%10<7?2:0)|(rand()%2); }
   frame(p); t++; i++; tot++; if(!play()) break; if(o&&!runs) fwrite(n.ram,1,0x800,o);
   long w=base+gain(i,mn(i,12))-pace(); if(w<slack) slack=w;
   const char*q=steer(); if(q||!env(base,i)||ahead()>a0+3*i){ if(bad++<10) printf("run %ld frame %d: %s env %d ahead %d\n",runs,i,q?q:"ok",env(base,i),ahead()); }
   if(R(0x0E)!=8||a0+3*i>=3072) break; }
  if(!runs) printf("recorded run: control lost after %d frames, $0E=%d, position %.2f px, envelope %.2f px\n",i,R(0x0E),pace()/256.0,(base+gain(i,mn(i,12)))/256.0); }
 printf("%ld runs, %ld frames, %ld outside, least room %.2f px\n",runs,tot,bad,slack/256.0); if(o) fclose(o); return bad!=0; }
