# How the proof of World 1-1 works

The statement is in [`OneOneExact.lean`](../lean/Smb/Level/OneOneExact.lean). Written out:

```lean
∀ inputs : List UInt8, inputs.length < 1943 → NoOverflow inputs →
  left (NES.runFrames inputs initial) = false ∧ cpuFault inputs = false
```

- One byte of `inputs` is controller 1 in one video frame, any combination of buttons. Controller 2 is idle. The run starts at power-on followed by one reset. Menu delays, Select, pauses, deaths and new games are all included.
- `left` ([Goal/OneOne](../lean/Smb/Goal/OneOne.lean)): the game is in gameplay mode and the world or level byte is not that of 1-1, at the end of a frame. It does not ask how that came about, so a glitch would count too.
- `cpuFault` ([Plan/CpuFault](../lean/Smb/Plan/CpuFault.lean)): the run reached something in the processor's part that the model does not know.
- `NoOverflow`: at every instruction, buffer 1's offset `$0300` is at most 52, and buffer 2's, `$0340`, at most 33 in play and 144 outside. See [memory corruption](memory-corruption.md).

## In one page

```
Hardware.timed    an NES run is a chain of runs of the game's frame routine; each charges at least one frame,
                  two when the area is cleared
Boot.boot         after 32 frames, for every input, the machine is in Boot.Start
legs              from each kind of state: safe until charge 1,910, or an event from which the next leg starts
----------------------------------------------------------------------------------------------------------------
any_1943          32 + 1,910 + 1: the exit is seen in the frame after
```

1. **From the console to the processor** ([Hardware](../lean/Smb/Hardware)). The game does all its work in the interrupt at the start of each frame. `Hardware.timed` turns a run of the NES model into a chain of runs of this routine on a plain
   processor with an arbitrary device behind the bus, and says how many frames they cost. What is proved from there on holds whatever is on the screen.
2. **One frame** ([Sum](../lean/Smb/Sum), [Level/Play](../lean/Smb/Level/Play)). For a stretch of a level, an [`Area`](../lean/Smb/Level/Play/Area.lean) says what is known of the memory: the map, the enemies, the loader, Mario's limits. A solver walks through the
   routine with sets of values instead of values and leaves a table: for each address, boxes that cover every state that can be there. The table is not trusted. A checker, proved correct, goes over it once, and `native_decide` runs that checker.
   [`Checks.frame`](../lean/Smb/Level/Play/Frame.lean) is the result: what one frame does to a state of the area, whatever is pressed.
3. **Movement.** Where bounds of single cells are not enough, the values are followed exactly: [`moveRam`](../lean/Smb/Level/Play) is Mario's movement as a function, and finite searches over it give the shortest times.
4. **Legs** ([Level/Leg](../lean/Smb/Level/Leg.lean)). Each stretch of the level hands the state and the time spent to the next. What Mario can do off the route (get hurt, die, run out of time, start again) is a leg as well, and mostly simply too late.

## The route and its times

Charges count from frame 32. The recorded run is on the last possible frame at every one of these boundaries.

| Boundary | Added | Total | Where |
|---|---:|---:|---|
| First control | 163 | 163 | [Bound/SweepResult](../lean/Smb/Bound/SweepResult.lean) (frame 195) |
| The bonus pipe | 368 | 531 | [Level/Pipe](../lean/Smb/Level/Pipe) (`Pipe.earliest`: 563 inputs, exact) |
| The bonus room's loader | 48 | 579 | [Level/Room](../lean/Smb/Level/Room) |
| Control in the room | 43 | 622 | |
| The side pipe | 111 | 733 | |
| The surface's loader | 160 | 893 | |
| Control on the surface | 122 | 1,015 | |
| The flagpole, held low | 240 | 1,255 | [Level/Surface](../lean/Smb/Level/Surface) |
| World 1-2 | 655 | 1,910 | |

The totals do not simply add up in the proof: a high grab at the pole comes earlier and costs more afterwards, a stomp or an injury changes his speed, and the way over the surface without the pipe has to be excluded.

## The parts

**Up to the pipe** ([Earliest](../lean/Smb/Level/Pipe/Earliest.lean)): seven legs, from boot to the first control before charge 530, the 31 frames after the earliest control (a search over all ways of accelerating, [`Launch`](../lean/Smb/Exec/Launch.lean)), play from there, play from any other
start, a death, the loss of a life, the end of a game.

**The way without the pipe** is too slow: [`no_surface_exit`](../lean/Smb/Level/Surface/Final.lean).

**From the exit pipe to the pole** ([CommonWhole](../lean/Smb/Level/Surface/CommonWhole.lean), `bound_1943`):

| What has to be known | Files in `Level/Surface`, unless it says otherwise |
|---|---|
| He is in normal control; the tick keeps it, or he is hit, takes the pole, or is in a pipe or a hole | `CommonNear`, `CommonPath` |
| He is hurt until control is back; a second hit kills him | `CommonStruck`, `CommonHurt`, `CommonHeal`, `Hit*`, `Purse*`, `Perch*`, `Tread*` |
| The map from the stairs to the pole | `LaidCharts`, `OpenClose`, `Void*` |
| No power-up from the exit pipe on | `PrizeLate`, `SixKept` |
| The pole's cells, the flag, the loader in front of a grab | `Tend*`, `StageAt`, `EdgeReach`, `Sweep*`, `SkyAt`, `BlocksTile` |
| No block bounces in front of a grab | `BlocksRace`, `Strike*`, `Score*`, `Nap*`, `Play/Bounce*` |
| The stairs' tiles behind a low grab | `Stone*`, `StairsAt` |
| A high grab with the screen far behind him comes late | `Lag*`, `Play/Lag*` |
| The two goombas stay in their row; a stomp leaves him low | `Lane*` |
| Who has not jumped since the pipe; no brick breaks right of pixel 3003 | `Fresh*`, `Lintel*`, `HitDrift` |
| What a grab costs until the level is left | `HangCost`, `Holds`, `LateGrab`, `CommonGrab`, `Play/Ending*`, `Play/Castle*` |

## Proofs that are not used by 1-1

- [Routine](../lean/Smb/Routine), [Buffer](../lean/Smb/Buffer) and [Movement](../lean/Smb/Movement) hold facts about single routines of the game, many from the first version of this project. 1-1 uses some of them. Others are about later levels: warp destinations, the Hammer Bro, jumpsprings, lifts, floor clips.
- Prepared for later levels: `Level/Play/Under` (World 1-2's underground as an area), `Drawing*` (the map stays as it was drawn, for any area), `Mast*`, `EdgeAny`, `PoleAny` (a pole in any column), `*Hop*`.
- [`UpperBound`](../lean/Smb/UpperBound.lean): the recorded warps run wins in 17,866 frames. [`LocalBound`](../lean/Smb/LocalBound.lean): from three frames before that, no input is faster.

## Working on it

- Lake assigns each module to a library in [lakefile.toml](../lean/lakefile.toml). Modules with proofs are not compiled to machine code. A definition that `native_decide` has to run fast belongs in a compiled library (`Smb.Exec.*`, `Smb.Sum.*`).
- A file near the bottom (`Nes`, `Sum/Solve`, `Level/Play/Area`) is under nearly everything: a change there rebuilds the whole proof.
- The descriptions of the areas are text files in [tools/sum](../tools/sum), copied into Lean by `embed.sh`. A new area needs such a text, made by the programs in `tools/sum/gen` from replays, and corrected until the checks pass.
- `#print axioms` on a theorem lists each computation it rests on.
