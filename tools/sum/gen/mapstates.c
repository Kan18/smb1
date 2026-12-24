// The level loader's states from the first control behind the exit pipe of 1-1 (`Rise.arrival`: column 184 is next), read off the ROM.
// Each run is one call at `$AF8F`, ending at `$AF92`. stdout: for each state "s I v.." (the cells C), then the cells written
// by the next call as "w A V", and "x TAG" at the end of the call. Then "g COL v0 .. v12" for the block buffer's columns 196 to 204.
// Build: cc -O2 -o mapstates mapstates.c ../../../emu/nes.c ; run: ./mapstates ROM
#include "../../../emu/nes.h"
#include <stdio.h>
#include <string.h>
#define NC 24
static const int C[NC]={0xe7,0xe8,0x6a0,0x71f,0x725,0x726,0x727,0x728,0x72a,0x72b,0x72c,0x72d,0x72e,0x72f,0x730,0x731,0x732,0x734,0x741,0x742,0x743,0x74e,0x75f,0x760};
static const int T[NC]={0x90,0xa6,24,0,11,8,1,0,12,1,94,0,0,92,255,255,5,6,0,2,0,1,0,0};
static NES n; static uint8_t wr[0x800];
int main(int argc,char**argv){ const int calls=176; if(argc<2||nes_load_rom(argv[1])) return 1; nes_power(&n); nes_reset(&n);
 for(int i=0;i<400;i++){ n.frame_done=0; unsigned f=100000; while(!n.frame_done&&f--) nes_step(&n); n.frame++; }
 memset(n.ram,0,0x800); for(int i=0;i<NC;i++) n.ram[C[i]]=T[i];
 for(int k=0;k<=calls;k++){
  printf("s %d",k); for(int i=0;i<NC;i++) printf(" %d",n.ram[C[i]]); printf("\n");
  if(k==calls) break;
  n.ram[0x773]=0; n.ram[0x340]=0; n.ctrl=0; n.nmi_line=n.nmi_pending=n.nmi_polled=0; n.pc=0xAF8F; n.s=0xF9; memset(wr,0,sizeof wr); nes_wr=wr;
  unsigned f=100000; while(n.pc!=0xAF92&&f--) nes_step(&n); nes_wr=0;
  if(!f||n.err||n.s!=0xF9){ fprintf(stderr,"stuck\n"); return 1; }
  for(int a=0;a<0x800;a++) if(wr[a]) printf("w %d %d\n",a,n.ram[a]); printf("x\n"); }
 for(int c=196;c<=204;c++){ int b=0x500+(c%32<16?0:0xD0)+c%16; printf("g %d",c); for(int r=0;r<13;r++) printf(" %d",n.ram[b+16*r]); printf("\n"); } }
