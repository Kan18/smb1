What the ROM draws around each flagpole. For the end of every level with a flagpole.

- `areas.py ROM`: decodes the object and enemy lists of every area with a flagpole, then all area pointers. Columns are absolute, with the distance to the pole in brackets.
- `polemap.c`: runs the game's own loader (`$9C22`, then `$92B0` call by call) and prints the block buffer's columns as they are drawn, and what the loader puts into the enemy slots.
  Slots 0 to 4 are emptied before each call, so the slot numbers are not those of play. Arguments: `ROM`, then five for each run: area pointer (hex), `$75F`, level (0..3), first page, pole column.
- `table.py`: a summary of that output (heights in front of the pole, tiles that can be hit, cells shared with the columns 32 to the left).

    cc -O2 -o /tmp/polemap polemap.c ../../emu/nes.c && /tmp/polemap ROM 25 0 0 0 198 25 0 1 11 198 22 3 0 0 225 30 7 0 0 376 | python3 table.py
