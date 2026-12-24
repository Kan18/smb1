# Tests on recorded movies

Emulator runs. Nothing here is a proof, and a premise that never fails here may still fail in other play. Results: [docs/levels.md](../../docs/levels.md).

```sh
mkdir -p scratch
for f in premises sync flag gain milestones offset; do cc -O3 -w -o scratch/$f tools/premises/$f.c emu/nes.c; done
python3 tools/premises/movie.py MOVIE.fm2 scratch/movie.bin      # one byte for each frame, without the first idle one
python3 tools/premises/tasbin.py scratch/tas.bin                 # the same for the warps TAS, from the generated Lean file
```

- `premises MOVIE [POKES]`: one line for each level, area and premise that failed, with the number of times, the first frame and an example.
- `flag MOVIE`: when the flag is up at the castle, which sets the last timer, and how many frames earlier it would have to be.
- `gain MOVIE`: the same by trial, for pipes too. The timers are set as if `s` frames had been saved. For flags it moves the game timer as well, and says so if some smaller saving ends in fireworks. 0 means that no `s` up to 60 helped. It does not see castles.
- `milestones MOVIE [FROM TO]`: every change of level, mode or routine.
- `offset MOVIE FRAME N`: at the first column drawn from FRAME on, `$0340` is set to each of the 256 values, and the next N frames are compared with the untouched run. These states are made by hand, not by input.
- `sync PRE N MOVIE D OUT R J POKES`: plays a movie level by level and shifts its inputs where our emulator and the movie's differ.

HappyLee and Mars608's warpless movie plays from power-on to the axe of 8-4 (frame 67,116) if one input is given twice. One run of the frame routine in 3-1, frame 17,407, takes just over a frame, and the next input is lost:

```sh
python3 -c "m=open('scratch/movie.bin','rb').read(); open('scratch/warpless.bin','wb').write(m[:17408]+m[17407:])"
```
