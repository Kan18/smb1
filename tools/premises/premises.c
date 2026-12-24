// prem MOVIE.bin [POKES]: tests the premises of the shared Lean files at the instructions where they are used, during play (mode 1, task 3).
// One line per level, area and premise that failed: how often, the first frame, and an example.
#include "../../emu/nes.h"
#include "../../emu/paths.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static NES n; static uint8_t T[4000000]; static int F;
typedef struct { char id[40]; int lv,ar,cnt,first; char ex[90]; } V; static V vs[4000]; static int nv;
static int lvl,area; static long tests[64];
static void bad(const char*id,const char*fmt,int a,int b,int c){ for(int i=0;i<nv;i++) if(vs[i].lv==lvl&&vs[i].ar==area&&!strcmp(vs[i].id,id)){ vs[i].cnt++; return; }
 if(nv==4000) return; V*v=&vs[nv++]; snprintf(v->id,40,"%s",id); v->lv=lvl; v->ar=area; v->cnt=1; v->first=F; snprintf(v->ex,90,fmt,a,b,c); }
#define R n.ram
static int in(int v,const int*l,int k){ while(k--) if(l[k]==v) return 1; return 0; }
#define IN(v,...) in(v,(int[]){__VA_ARGS__},sizeof((int[]){__VA_ARGS__})/sizeof(int))
static int step1(uint8_t*q){ int c=((q[0]&2)^(q[1]&2))?1:0; for(int k=0;k<7;k++){ int o=q[k]&1; q[k]=(q[k]>>1)|(c<<7); c=o; } return 0; }
static int chain(uint8_t*r,int b,int lim){ int i=0; for(int f=0;f<=lim;f++){ if(i>lim) return -1; if(!r[b+i]) return i; if(!(r[b+i+2]&0x3f)) return -1; i+=3+((r[b+i+2]&0x40)?1:(r[b+i+2]&0x3f)); } return -1; }
static void committed(const char*w,int l1,int l2){ int a=chain(R,0x301,l1),b=chain(R,0x341,l2); char id[40]; snprintf(id,40,"buffers whole %s",w); if(a!=R[0x300]) bad(id,"buffer 1: chain %d, offset %d%.0d",a,R[0x300],0); else if(b<0||(R[0x340]&&R[0x340]!=b)) bad(id,"buffer 2: chain %d, offset %d%.0d",b,R[0x340],0); }
static const int LOADED[]={0x71A,0x71C,0x73D,0x71F,0x725,0x726,0x72C}; 
static const int MINE[]={0x6D,0x86,0x400,0x71B,0x71D,0x3A1,0x33,0x45,0x700,0x703,0x705,0x70A,0x6FF,0x71A,0x71C};
static const int MORE[]={0x57,0x9F,0x433,0x1D,0x0E,0x747,9,0x70B,0x70D,0x756,0x6DE};
static uint8_t E0[0x800],S0[0x800],A0[0x800],C0[0x800],FO[0x800],L0[0x800]; static int hE,hS,hA,hC,hF,hL,struck;
#define held(from,list,id) for(unsigned k=0;k<sizeof list/sizeof*list;k++) if(R[list[k]]!=from[list[k]]) bad(id,"$%03X: %02X -> %02X",list[k],from[list[k]],R[list[k]])
static int P16(uint8_t*r,int h,int l){ return r[h]*256+r[l]; }
static void aircheck(uint8_t*from,const char*id){ char b[40]; if(R[0x9F]!=from[0x9F]&&!IN(R[0x9F],0,1,0xFC,0xFE)){ snprintf(b,40,"%s: $9F",id); bad(b,"%02X -> %02X, x %d",from[0x9F],R[0x9F],P16(R,0x6D,0x86)); }
 if(R[0x433]!=from[0x433]&&R[0x433]){ snprintf(b,40,"%s: $433",id); bad(b,"%02X -> %02X, x %d",from[0x433],R[0x433],P16(R,0x6D,0x86)); } if(R[0x1D]!=from[0x1D]&&!IN(R[0x1D],0,1,2)){ snprintf(b,40,"%s: $1D",id); bad(b,"%02X -> %02X, x %d",from[0x1D],R[0x1D],P16(R,0x6D,0x86)); } }
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); int len=fread(T,1,sizeof T,f); fclose(f); int pk[64][2],np=0; if(c>2&&(f=fopen(v[2],"r"))){ while(np<64&&fscanf(f,"%d %d",&pk[np][0],&pk[np][1])==2) np++; fclose(f); }
 nes_load_rom(ROM_FILE); nes_power(&n);nes_reset(&n); int play=0; long pf=0; static int mx300[64],mx340[64],ml300[64],ml340[64]; uint8_t p77=0; int waitf=0; static int plays[64];
 for(int i=0;i<len;i++){ F=i+1; for(int k=0;k<np;k++) if(pk[k][0]==i){ int q=((pk[k][1]*21)%32767+32767)%32767; while(q--) step1(R+0x7a7); }
  n.pad[0]=T[i];n.pad[1]=0;n.polls=0;n.frame_done=0; unsigned fu=400000; int pcx=-1,ends=0;
  while(!n.frame_done&&fu--){ int pc=n.pc; int was=R[0x770]==1&&R[0x772]==3; 
   if(i>=40) switch(pc){ 
    case 0x8082: play=was; if(play){ lvl=(R[0x75f]&7)*4+(R[0x75c]&3); area=R[0x750]&0x7f; plays[lvl]++; pf++; } memcpy(E0,R,0x800); hE=1; hS=hA=hC=hF=hL=0; struck=0; if(n.s!=0xFC&&play) bad("stack pointer at entry","S=%02X%.0d%.0d",n.s,0,0);
      if(play){ if(!(R[0x340]==0||R[0x773]==6)) bad("Between.two: $340=0 or $773=6","$340=%d $773=%d%.0d",R[0x340],R[0x773],0); if(!IN(R[0x773],0,6)) bad("selector $773 in {0,6}","$773=%d, x %d%.0d",R[0x773],P16(R,0x6D,0x86),0); committed("at entry (52/33)",52,33);
       if(R[0x7f8]>9||R[0x7f9]>9||R[0x7fa]>9) bad("timer digits","%d %d %d",R[0x7f8],R[0x7f9],R[0x7fa]); for(int a=0x134;a<=0x138;a++) if(R[a]) bad("addends $134-$138 = 0","$%03X=%02X%.0d",a,R[a],0); for(int a=0x30;a<=0x32;a++) if(R[a]>=0x30) bad("slots $30-$32 < $30","$%03X=%02X%.0d",a,R[a],0);
       if(R[0x787]>0x18) bad("$787 <= $18","%02X%.0d%.0d",R[0x787],0,0); if(!IN(R[0x776],0,1,0x80,0x81)) bad("$776","%02X%.0d%.0d",R[0x776],0,0); int m=R[0x778]; if((m&0xA8)||!(m&0x10)) bad("$778 in S778","%02X%.0d%.0d",m,0,0); if(!IN(m,0x10,0x11,0x14,0x15)) bad("$778 in {10,11,14,15}","%02X%.0d%.0d",m,0,0);
       if(R[0x704]) bad("dry: $704 = 0","%02X, x %d%.0d",R[0x704],P16(R,0x6D,0x86),0); if(R[0x70E]) bad("no springboard: $70E = 0","%02X, x %d%.0d",R[0x70E],P16(R,0x6D,0x86),0); if(R[0x398]) bad("no vine: $398 = 0","%02X, x %d%.0d",R[0x398],P16(R,0x6D,0x86),0);
       if(R[0x763]!=R[0x75c]) bad("lateG: $763 = $75C","$763=%d $75C=%d%.0d",R[0x763],R[0x75c],0); if(R[0x766]!=R[0x75f]) bad("lateG: $766 = $75F","$766=%d $75F=%d%.0d",R[0x766],R[0x75f],0); if(R[0x753]) bad("$753 = 0","%d%.0d%.0d",R[0x753],0,0); if(R[0x6D6]) bad("$6D6 = 0","%d, x %d%.0d",R[0x6d6],P16(R,0x6D,0x86),0);
       if(R[0x0E]==8){ if(R[0x3A1]) bad("Steer.edge: $3A1 = 0","%02X, x %d%.0d",R[0x3A1],P16(R,0x6D,0x86),0); } } break;
    case 0x808F: if(play){ if(n.s!=0xFC) bad("S=$FC at $808F","%02X%.0d%.0d",n.s,0,0); if((n.p&0x3c)!=0x24) bad("flags at $808F","%02X%.0d%.0d",n.p,0,0);} break;
    case 0x80E4: if(play&&(R[0x340]||R[0x773])) bad("$340 = $773 = 0 at $80E4","%d %d%.0d",R[0x340],R[0x773],0); break;
    case 0x8178: if(play){ ends++; play=0; if(was){ if(hF){ (void)0 ; } } 
       if((R[0x77F]!=(E0[0x77F]?E0[0x77F]-1:0x14))&&!(R[0x77F]==E0[0x77F]&&(R[9]==E0[9]||E0[0x747]>=2))) bad("PhaseStep of $77F","%02X -> %02X%.0d",E0[0x77F],R[0x77F],0);
       if(!was){ if(R[0x772]) bad("Late.task: $772 = 0","%d, mode %d%.0d",R[0x772],R[0x770],0); if(!IN(R[0x770],1,3)) bad("Late.mode: $770 in {1,3}","mode %d, x %d%.0d",R[0x770],P16(R,0x6D,0x86),0); if(R[0x340]) bad("Late.empty: $340 = 0","%d%.0d%.0d",R[0x340],0,0); committed("Late (52/33)",52,33); if(R[0x75c]!=E0[0x75c]||R[0x75f]!=E0[0x75f]) bad("play ends with another level (a `leave`)","mode %d, to W%d-%d",R[0x770],R[0x75f]+1,R[0x75c]+1); }
       else { if(R[0x75c]!=E0[0x75c]||R[0x75f]!=E0[0x75f]) bad("level or world changes in play","to W%d-%d%.0d",R[0x75f]+1,R[0x75c]+1,0);
        if(hF&&hE){ static const int M0[]={0x6D,0x86,0x400,0x71B,0x71D,0x33,0x45,0x700,0x703,0x705,0x70A,0x6FF}; held(FO,M0,"nothing behind $AEF6 moves him (Drift)"); if(R[0x3A1]!=FO[0x3A1]) bad("Drift: $3A1 held","%02X -> %02X, x %d",FO[0x3A1],R[0x3A1],P16(R,0x6D,0x86)); if(R[0x57]!=FO[0x57]&&R[0x57]) bad("Drift: $57 held or 0","%02X -> %02X, x %d",FO[0x57],R[0x57],P16(R,0x6D,0x86)); aircheck(FO,"enemies' turn"); if(R[0x0E]!=FO[0x0E]&&!IN(R[0x0E],9,0xA,0xB,0xC,8,0)) bad("enemies' turn sets $0E in {9,A,B,C}","%d -> %d%.0d",FO[0x0E],R[0x0E],0); if(R[9]!=FO[9]) bad("$09 held behind $AEF6","%.0d%.0d%.0d",0,0,0); } } } break;
    case 0xB0E9: if(play){ memcpy(S0,R,0x800); hS=1; if(n.s!=0xF7) bad("S=$F7 at $B0E9","%02X%.0d%.0d",n.s,0,0); if(R[0x0E]==8){ int x=P16(R,0x6D,0x86),l=P16(R,0x71A,0x71C),r=P16(R,0x71B,0x71D); if(R[0x70B]) bad("Steer.size","%d%.0d%.0d",R[0x70B],0,0); if(((r-l)&0xffff)!=255) bad("Steer.edge: right = left+255","left %d right %d x %d",l,r,x); if(((x-l+1)&0xffff)>0xF1) bad("Steer.shown: on the screen","x %d left %d%.0d",x,l,0); if(l>=0xFF00) bad("world end","%d%.0d%.0d",l,0,0); if(!(R[0x57]<=0x28||R[0x57]>=0xD8)) bad("speedOk $57","%02X, x %d%.0d",R[0x57],x,0);
        if(R[0x1D]>2) bad("Falls.state: $1D in 0..2","%d, x %d%.0d",R[0x1D],x,0); int V_=R[0x9F],fv=R[0x433],d=R[0x70A]; if(!IN(d,0,0x28,0x60,0x70,0x90)) bad("Falls: gravity $70A","%02X, x %d%.0d",d,x,0); if(!(V_>=0xF8||V_<=3||(V_==4&&fv<0x80)||(V_==5&&fv<0x10&&d==0x90))) bad("Falls: speed $9F","%02X.%02X, x %d",V_,fv,x); if(!R[0x74E]) bad("$74E (area type) is not 0","x %d%.0d%.0d",x,0,0); } } break;
    case 0xAFC8: if(play&&(n.a!=n.y||n.a>3)) bad("scroll by 0..3","A=%d Y=%d x %d",n.a,n.y,P16(R,0x6D,0x86)); break;
    case 0xB15A: if(play&&hS&&S0[0x0E]==8){ int l0=P16(S0,0x71A,0x71C),l1=P16(R,0x71A,0x71C); if(l1<l0||l1>l0+3) bad("Stepped: screen by 0..3","%d -> %d%.0d",l0,l1,0); if(((R[0x73D]-S0[0x73D])&255)!=l1-l0) bad("count and screen together","%d %d%.0d",R[0x73D]-S0[0x73D],l1-l0,0); if(!(R[0x57]<=0x28||R[0x57]>=0xD8)) bad("speedOk $57 after","%02X%.0d%.0d",R[0x57],0,0); int V_=R[0x9F],fv=R[0x433],d=R[0x70A]; if(!R[0x704]&&!S0[0x70E]&&S0[0x1D]<3&&!(V_>=0xF8||V_<=3||(V_==4&&fv<0x80)||(V_==5&&fv<0x10&&d==0x90))) bad("Falls kept by moveRam","%02X.%02X, x %d",V_,fv,P16(R,0x6D,0x86)); } if(play){ memcpy(A0,R,0x800); hA=1; } break;
    case 0xDF4B: if(play&&hA&&!hF){ hC++; } break;
    case 0xB15D: if(play&&hA){ held(A0,LOADED,"collision holds the loader's cells and screen"); int dx=P16(R,0x6D,0x86)-P16(A0,0x6D,0x86); if(dx>1||dx<-1) bad("collision moves him by at most 1","%d -> %d, $1D=%d",P16(A0,0x6D,0x86),P16(R,0x6D,0x86),R[0x1D]); if(hC>1) bad("at most one push in the collision","%d%.0d%.0d",hC,0,0); static const int H2[]={0x400,0x71B,0x71D,0x3A1,0x33,0x45,0x700,0x703,0x705,0x70A}; held(A0,H2,"collision holds his other cells"); if(R[0x57]!=A0[0x57]&&R[0x57]) bad("collision: $57 held or 0","%02X -> %02X, x %d",A0[0x57],R[0x57],P16(R,0x6D,0x86)); aircheck(A0,"collision"); } break;
    case 0xAEF6: if(play){ memcpy(FO,R,0x800); hF=1; if(n.s!=0xF9) bad("S=$F9 at $AEF6","%02X%.0d%.0d",n.s,0,0); if(R[0x340]) bad("$340 = 0 at $AEF6","%d%.0d%.0d",R[0x340],0,0); if(!IN(R[0x773],0,6)) bad("$773 at $AEF6","%d%.0d%.0d",R[0x773],0,0);} break;
    case 0xDF81: break;
    case 0xAF6F: if(play){ if(R[0x340]) bad("loadCut: $340 = 0 at $AF6F","%d, x %d%.0d",R[0x340],P16(R,0x6D,0x86),0); if(!IN(R[0x773],0,6)) bad("loadCut: $773 in {0,6} at $AF6F","%d%.0d%.0d",R[0x773],0,0);} break;
    case 0xAF8F: if(play){ memcpy(L0,R,0x800); hL=1; } break;
    case 0xAF92: if(play&&hL){ held(L0,MINE,"loader leaves him and the screen alone"); held(L0,MORE,"loader leaves him and the screen alone"); int c0=16*L0[0x725]+L0[0x726],c1=16*R[0x725]+R[0x726],t=(L0[0x71F]?L0[0x71F]:8)-1; if(R[0x71F]!=t||c1!=c0+((t==4||t==0)?1:0)) bad("loader: one task, columns in order (Ticked)","column %d -> %d, task %d",c0,c1,R[0x71F]); hL=0; } break;
    case 0xD948: if(play&&!IN(n.a,9,0xA,0xB,0xC)) bad("SetPRout with $0E in {9,A,B,C}","%d%.0d%.0d",n.a,0,0); if(play&&n.a==0xB&&R[0x756]) bad("dies only small","$756=%d%.0d%.0d",R[0x756],0,0); break;
    case 0xDD07: if(play&&(n.s!=0xF4||!IN(n.y,1,8,15)||R[0xCE]>=0xD0)) bad("probeCut","S=%02X Y=%d y=%02X",n.s,n.y,R[0xCE]); break;
    case 0x90CC: if(n.y==0x4B) waitf=1; break;
   }
   nes_step(&n);
   if(i>=40){ int now=R[0x770]==1&&R[0x772]==3; int l=lvl; if(now){ if(R[0x300]>mx300[l]) mx300[l]=R[0x300]; if(R[0x340]>mx340[l]) mx340[l]=R[0x340]; } else if(R[0x770]){ if(R[0x300]>ml300[l]) ml300[l]=R[0x300]; if(R[0x340]>ml340[l]) ml340[l]=R[0x340]; } } }
  n.frame++; if(play) bad("handler not finished in its frame","x %d%.0d%.0d",P16(R,0x6D,0x86),0,0); }
 printf("%ld handler runs in play\n",pf); printf("level: runs, highest $300/$340 in play, and outside play before the next level's play\n"); for(int l=0;l<32;l++) if(plays[l]) printf("%d-%d: %d  %d/%d  %d/%d\n",l/4+1,l%4+1,plays[l],mx300[l],mx340[l],ml300[l],ml340[l]);
 for(int i=0;i<nv;i++) printf("%d-%d\t%02x\t%s\t%d\tf%d\t%s\n",vs[i].lv/4+1,vs[i].lv%4+1,vs[i].ar,vs[i].id,vs[i].cnt,vs[i].first,vs[i].ex); }
