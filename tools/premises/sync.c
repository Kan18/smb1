// sync PRE.bin NPRE MOVIE.bin D OUT.bin R J POKES: the first NPRE inputs of PRE, then MOVIE with its index shifted by D. If a level is not finished,
// the random numbers are set on by whole frame rules (up to J) and D is searched again (within R); each such change is written to POKES.
#include "../../emu/nes.h"
#include "../../emu/paths.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static NES n,s0; static uint8_t A[4000000],B[4000000],O[4000000]; static int lb,N;
static void fr(int p){ n.pad[0]=p;n.pad[1]=0;n.polls=0;n.frame_done=0; unsigned fu=400000; while(!n.frame_done&&fu--) nes_step(&n); n.frame++; }
static int step1(uint8_t*q){ int c=((q[0]&2)^(q[1]&2))?1:0; for(int k=0;k<7;k++){ int o=q[k]&1; q[k]=(q[k]>>1)|(c<<7); c=o; } return 0; }
static void rng(int rules){ int k=((rules*21)%32767+32767)%32767; while(k--) step1(n.ram+0x7a7); }
#define LV (n.ram[0x75f]*8+n.ram[0x75c])
// plays from n (after N inputs) until the level byte pair changes in mode 1 or the final victory; returns frames or -1
static int level(int d,int cap){ int L=LV,lives=n.ram[0x75a]; for(int k=0;k<cap;k++){ int i=N+k+d; int in=i>=0&&i<lb?B[i]:0; O[N+k]=in; fr(in); uint8_t*r=n.ram;
   if(r[0x770]==1&&r[0x772]==3&&(r[0xe]==0xb||(r[0xe]==8&&r[0xb5]>1&&r[0xb5]<5))) return -1; if((int)r[0x75a]<lives||r[0x75a]>200) return -1; if(r[0x770]==0||r[0x770]==3) return -1;
   if(r[0x770]==2&&r[0x75f]==7) return k+1; if(LV!=L) return k+1; if(i>=lb+200) return -1; } return -1; }
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); int la=fread(A,1,sizeof A,f); fclose(f); f=fopen(v[3],"rb"); lb=fread(B,1,sizeof B,f); fclose(f);
 N=atoi(v[2]); int d=atoi(v[4]),R=atoi(v[6]),J=atoi(v[7]); static int P[64][2]; int np=0; nes_load_rom(ROM_FILE); nes_power(&n);nes_reset(&n); for(int i=0;i<N;i++){ O[i]=A[i]; fr(A[i]); }
 for(;;){ s0=n; int L=LV; int k=level(d,9000); if(k<0){ int bk=1<<30,bd=d,bj=0; for(int j=0;j<=2*J&&bk==1<<30;j++){ int jj=(j&1)?-(j+1)/2:j/2; for(int q=0;q<=2*R;q++){ int dd=d+21*jj+((q&1)?-(q+1)/2:q/2); n=s0; rng(jj); int e=level(dd,9000); if(e>0&&e<bk){ bk=e; bd=dd; bj=jj; } } }
    if(bk==1<<30){ printf("W%d-%d at f%d: nothing within %d of %d finishes it\n",L/8+1,L%8+1,N,R,d); break; } d=bd; n=s0; rng(bj); if(np<64){ P[np][0]=N; P[np++][1]=bj; } k=level(d,9000); printf("  random numbers %d rules on,",bj); printf("  shift now %d\n",d); }
   printf("W%d-%d f%d..f%d\n",L/8+1,L%8+1,N,N+k); fflush(stdout); N+=k; if(n.ram[0x770]==2&&n.ram[0x75f]==7){ printf("THE END at f%d\n",N); break; } }
 f=fopen(v[5],"wb"); fwrite(O,1,N,f); fclose(f); f=fopen(v[8],"w"); for(int i=0;i<np;i++) fprintf(f,"%d %d\n",P[i][0],P[i][1]); fclose(f); }
