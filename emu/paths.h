// Files that are not in the repository (cartridge, movies). A path is relative to the repository's root. It is found from any
// folder inside the repository; from elsewhere set SMB_ROOT.
#pragma once
#include <stdio.h>
#include <stdlib.h>
static inline const char *repo_file(const char *rel) {
  static char buf[8][1024]; static int k;   // the last eight results stay valid
  char *p = buf[k++ & 7]; const char *root = getenv("SMB_ROOT");
  if (root) { snprintf(p, 1024, "%s/%s", root, rel); return p; }
  char up[64] = "";
  for (int i = 0; i < 10; i++) {
    snprintf(p, 1024, "%s%s", up, rel);
    FILE *f = fopen(p, "rb"); if (f) { fclose(f); return p; }
    snprintf(up + 3 * i, 4, "../");
  }
  return rel;
}
#define ROM_FILE      repo_file("Super Mario Bros. (World).nes")
#define WARPS_TAS     repo_file("downloads/tas1715/happylee-supermariobros,warped.fm2")
#define WARPLESS_TAS  repo_file("downloads/warpless-mesen-accurate-retimed.fm2")
