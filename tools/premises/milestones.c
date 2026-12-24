// milestones: every change of world/level/area number, mode, task (3 or 0), and routine $0E
#include "../../emu/nes.h"
#include "../../emu/paths.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static NES n; static uint8_t tas[4000000];
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); int len=fread(tas,1,sizeof tas,f); fclose(f); int from=c>2?atoi(v[2]):0,to=c>3?atoi(v[3]):1<<30;
 nes_load_rom(ROM_FILE); nes_power(&n);nes_reset(&n); uint8_t p[0x800]; memcpy(p,n.ram,0x800);
 for(int i=0;i<len&&i<to;i++){ n.pad[0]=tas[i];n.pad[1]=0;n.polls=0;n.frame_done=0; unsigned fu=400000; while(!n.frame_done&&fu--) nes_step(&n); n.frame++; uint8_t*r=n.ram;
  int ch=r[0x770]!=p[0x770]||(r[0x772]!=p[0x772]&&(r[0x772]==3||r[0x772]==0))||r[0x75f]!=p[0x75f]||r[0x75c]!=p[0x75c]||(r[0x770]&&r[0x772]==3&&r[0xe]!=p[0xe]);
  if(ch&&i+1>=from) printf("%d W%d-%d n%d a%02x mode%d/%d e%d x%d y%d t%d%d%d 77f=%02x\n",i+1,r[0x75f]+1,r[0x75c]+1,r[0x760],r[0x750],r[0x770],r[0x772],r[0xe],r[0x6d]*256+r[0x86],r[0xce],r[0x7f8],r[0x7f9],r[0x7fa],r[0x77f]);
  memcpy(p,r,0x800); } }
