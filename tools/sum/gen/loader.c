// The level loader's states: from tuples of its cells (as `area` writes them, kind 2), every state the ROM's loader
// goes through after them. It runs `$AF67`-`$AF92` with the scroll count high, so that each run does one task.
// stdin: tuples in decimal. stdout: "s v.." for a state while the object list lasts, "d v.." for one of the 16 tasks
// after its end (from then on only the column and the task number change).
#include "../../../emu/nes.h"
#include "../../../emu/paths.h"
#include <stdio.h>
#include <string.h>
#define NC 25
int C[NC]={0xe7,0xe8,0x6a0,0x725,0x726,0x727,0x728,0x72a,0x72b,0x72c,0x72d,0x72e,0x72f,0x730,0x731,0x732,0x734,0x741,0x742,0x743,0x74e,0x75d,0x75f,0x760,0x71f};
void rec_w(int a, int v){ (void)a; (void)v; }
static NES n;
static int ended(void){ int p=(n.ram[0xe7]|n.ram[0xe8]<<8)+n.ram[0x72c];
 return PRG[p-0x8000]==0xfd&&n.ram[0x730]>127&&n.ram[0x731]>127&&n.ram[0x732]>127&&n.ram[0x71f]==0&&n.ram[0x728]==0; }
int main(void){ if(nes_load_rom(ROM_FILE)) return 1; nes_power(&n); nes_reset(&n);
 for(int i=0;i<400;i++){ n.frame_done=0; unsigned f=100000; while(!n.frame_done&&f--) nes_step(&n); n.frame++; }
 int t[NC]; while(1){ for(int i=0;i<NC;i++) if(scanf("%d",&t[i])!=1) return 0;
  for(int i=0;i<NC;i++) n.ram[C[i]]=t[i];
  int after=ended()?1:0;
  for(int k=0;k<6000&&after<=16;k++){
   n.ram[0x773]=0; n.ram[0x73d]=0x40; n.ram[0x340]=0; n.ram[0x723]=1; for(int i=0xf;i<0x15;i++) n.ram[i]=0;
   n.ctrl=0; n.nmi_line=n.nmi_pending=n.nmi_polled=0; n.pc=0xAF67; n.s=0xF9; unsigned f=100000; while(n.pc!=0xAF92&&f--) nes_step(&n);
   if(!f||n.err){ fprintf(stderr,"stuck\n"); return 1; }
   printf(after?"d":"s"); for(int i=0;i<NC;i++) printf(" %d",n.ram[C[i]]); printf("\n");
   if(after) after++; else if(ended()) after=1; } } }
