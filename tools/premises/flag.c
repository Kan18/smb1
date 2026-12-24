#include "../../emu/nes.h"
#include "../../emu/paths.h"
#include <stdio.h>
#include <stdlib.h>
static NES n; static uint8_t T[100000];
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); int len=fread(T,1,sizeof T,f); fclose(f); nes_load_rom(ROM_FILE); nes_power(&n);nes_reset(&n); int p=0,g=0,pe=0;
 for(int i=0;i<len;i++){ int L=n.ram[0x75f]*10+n.ram[0x75c]; n.pad[0]=T[i];n.pad[1]=0;n.polls=0;n.frame_done=0; unsigned fu=400000; while(!n.frame_done&&fu--) nes_step(&n); n.frame++; uint8_t*r=n.ram; if((r[0xe]==4||r[0xe]==5)&&pe==8) g=i+1; pe=r[0xe];
  if(r[0x746]==4&&p==3) printf("W%d-%d grab f%d, flag up f%d phase %d, a rule earlier needs %d; ",L/10+1,L%10+1,g,i+1,r[0x77f],21-r[0x77f]); if(r[0x746]==5&&p==4) printf("leaves f%d\n",i+1); p=r[0x746]; } }
