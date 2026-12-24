I wanted to see if Claude/GPT could produce a formal proof of whether the SMB1 TAS is optimal. Note that the rest of the README and the repo is AI-generated and I haven't reviewed it thoroughly myself.

# Super Mario Bros. TAS optimality

**World 1-1 cannot be left in fewer than 1,943 frames from power-on, and the TAS does it in 1,943.** This is proved in [Lean](https://lean-lang.org) against the code of the original cartridge, for every sequence of controller inputs: any route, dying,
pausing, running out of time, waiting in the menu.

- [`any_1943`](lean/Smb/Level/OneOneExact.lean): no input shorter than 1,943 frames leaves World 1-1.
- [`exact_1943`](lean/Smb/Level/OneOneExact.lean): with the recorded run, 1,943 is exactly the minimum.

The recording is [HappyLee's warps TAS](https://tasvideos.org/1715M). Whether it is the fastest way through the whole game is open, and so is every level after 1-1.

## What is assumed

- **No buffer overflow (`NoOverflow`).** The theorem is about inputs that keep the fill levels of the game's two picture buffers within their limits. The game can break these limits, so this is a real gap. [What an overflow does](docs/memory-corruption.md)
- **The model of the console.** [`Nes.lean`](lean/Smb/Nes.lean) and [`Cpu.lean`](lean/Smb/Cpu.lean) say what an NES does. That a real console does the same is not proved. The run starts at power-on followed by one soft reset, with one byte of controller 1
  a frame and controller 2 idle. Where the model does not know what the hardware does, a guard trips. The theorem includes that no guard in the processor's part trips before frame 1,943. The guards about the exact timing of the picture unit are left out. [More about the model](docs/model.md)
- **Lean's compiler.** The proof rests on about 8,800 finite computations, run as compiled code by `native_decide` or checked from a SAT certificate by `bv_decide`. It has no `sorry` and no axiom of its own.
- **Not checked yet:** a build of the whole proof from nothing, in one go, has not been run to the end.

## The whole game

In frame 17,866 the TAS has beaten the game in the model ([`upper_bound`](lean/Smb/UpperBound.lean)). **It is not the fastest way to end the game if both controllers may be used.** In December 2026 runs appeared that overflow a picture buffer in 2-1, make the game jump
into its own memory and reach World 8 from there. [How they work](docs/memory-corruption.md#runs-that-end-the-game-early). A theorem about the whole game has to say whether it allows this.

## Build

You need [elan](https://github.com/leanprover/elan), Python 3.10 or later, a C compiler and Make, and two files that are not in the repository:

- `Super Mario Bros. (World).nes`, with PRG+CHR MD5 `8e3630186e35d477231bf8fd50e54cdd`, in this folder.
- `happylee-supermariobros,warped.fm2` from [publication #1715](https://tasvideos.org/1715M), under `downloads/tas1715/`.

```sh
ROM='Super Mario Bros. (World).nes'
TAS='downloads/tas1715/happylee-supermariobros,warped.fm2'
python3 lean/scripts/gen_data.py "$ROM" "$TAS" lean/Smb/Data
scripts/build.sh                                # the model, the statements, the replay of 1-1: a minute or two
scripts/build.sh Smb.Level.OneOneExact          # the proof
```

The proof is about 2,200 files and takes many hours; some files need several GB of memory each. `LEAN_MAX_JOBS` says how many compilers may run at once (4 if not set). Smaller things to build: `Smb.UpperBound` replays the whole TAS, `Smb.Bound.SweepResult` proves that control comes in frame 195
at the earliest, `Smb.LocalBound` that nothing is faster from three frames before the end.

`gen_data.py` checks both files and writes every piece of the cartridge or the movie that the proofs need. The proofs name excerpts of the cartridge by address and length (`smbPrg% 0xB0E9 66`), so run it again after adding one.

## Replay

```sh
make -C emu
emu/replay "$ROM" "$TAS" --tas-startup
emu/movieinfo "$ROM" "$TAS"
```

The C emulator follows the Lean model and is much faster. [The input workbench](docs/tas-workbench.md) shows how to branch from a movie and how to take pictures.

## Where things are

| | |
|---|---|
| [How the proof works](docs/proof.md) | the statement, the parts, where each is |
| [The 32 levels](docs/levels.md) | how close the best known play is to the next frame rule in each, and what a proof has to deal with |
| [Memory corruption](docs/memory-corruption.md) | overflows, the runs that use them, and what they mean for a theorem |
| [Later levels](docs/later-levels.md), [frame timing](docs/frame-timing.md), [buffer semantics](docs/buffer-semantics.md), [buffer cell map](docs/buffer-cell-map.md) | facts about the game |
| [lean/Smb](lean/Smb) | the model (`Nes`, `Cpu`, `Game`), the statement (`Goal`, `Plan`), the console's side (`Hardware`, `Boot`), the checker (`Sum`, `Abs`), the levels (`Level`, `Bound`), single routines (`Routine`, `Buffer`, `Sim`) |
| [tools](tools/README.md), [analysis](analysis) | programs that make the tables which Lean checks, search for routes, and test guesses. Nothing in them is trusted |

An earlier and unfinished attempt at 1-1 is in [the repository's first commit](https://github.com/Kan18/smb1/tree/48e7b4263e564c1539bc90fb582efe32f6bfd2da).

## License

The original project code and documentation are available under the [MIT License](LICENSE). The cartridge ROM, TAS movies, and generated files containing their data are supplied or produced locally and are outside the scope of this license.
