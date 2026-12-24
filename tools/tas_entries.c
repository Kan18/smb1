// The RAM at every run of the game's frame routine ($8082) in the recorded movie, from frame 32 until World 1-1 is left, and the
// controller byte of that frame. lean/scripts/gen_data.py makes lean/Smb/Exec/Game/TasData.lean from it.
// usage: tas_entries ROM MOVIE OUT     each record: 2048 bytes of RAM, 1 byte of input
#include "../emu/nes.h"
#include "../emu/movie.h"
#include <stdio.h>
#include <string.h>

int main(int c, char **v) {
  static Movie m; static NES n; char err[128];
  if (c != 4) { fprintf(stderr, "usage: tas_entries ROM MOVIE OUT\n"); return 2; }
  if (nes_load_rom(v[1])) { fprintf(stderr, "cannot read the cartridge\n"); return 1; }
  if (movie_load(v[2], &m, err) || movie_align(&m, err)) { fprintf(stderr, "%s\n", err); return 1; }
  FILE *o = fopen(v[3], "wb"); if (!o) { perror(v[3]); return 1; }
  nes_power(&n); nes_reset(&n);
  for (int f = 0; f < 1943; f++) {
    n.pad[0] = m.p1[f]; n.pad[1] = 0; n.polls = 0; n.frame_done = 0;
    while (!n.frame_done) {
      nes_step(&n);
      if (n.pc == 0x8082 && f >= 32) { fwrite(n.ram, 1, 2048, o); fwrite(&n.pad[0], 1, 1, o); }
    }
    n.frame++;
  }
  return fclose(o) ? 1 : 0;
}
