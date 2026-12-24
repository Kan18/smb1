# Tools

Programs around the proof. They only propose: Lean checks every table that they make. The C programs find the cartridge from any folder inside the repository ([emu/paths.h](../emu/paths.h)). More tools for single routines are in [analysis](../analysis).

| | |
|---|---|
| [sum](sum) | Descriptions of areas for the frame checks. `embed.sh` copies one into Lean; `gen/` has the programs that made the first version of a text from replays and from the level loader (`build.sh` compiles them) |
| [sweep](sweep) | Turn the output of Lean's `propose` functions for menus and loads into Lean files (`Smb/Bound/Sweep*`). `show_frontier.py` prints the states at a boundary |
| [premises](premises/README.md) | Test on recorded movies what the shared Lean files take for granted, and how near a movie is to the next frame rule |
| [pole](pole/README.md) | What the game draws around each flagpole |
| [hw/gen_exec.py](hw/gen_exec.py) | Writes the files with one lemma for each opcode in `Smb/Hardware` |
| `tas_entries.c` | The machine's memory at each frame of the recorded 1-1, for `gen_data.py` |
