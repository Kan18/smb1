# The 32 levels: what a lower bound has to deal with

From surveys with an emulator and the disassembly in December 2026. **Nothing here is proved except 1-1.** The recorded run is HappyLee and Mars608's warpless movie; it plays on our model from power-on to the axe of 8-4 in frame 67,116, if one input in 3-1 (frame 17,407) is given twice.

## How many frames must be saved for a frame rule

The game leaves a level only every 21 frames. "To save" is how much earlier the movie would have to be at the event that ends the level to gain a rule. "Lost" is what the movie loses against 2.5 pixels a frame (1.5 under water).

| Level | To save for a rule | Lost by the movie | What decides it |
|---|---:|---:|---|
| 1-1 | 22 | - | Proved. |
| 1-2 | 23 | 55.8 | Speed leaves 22.2: tight. |
| 1-3 | 22 | 225 | Skip from inside the floor; lifts that carry him; a mushroom on the way. |
| 1-4 | 21* | 102 | 84 of it for the fire flower. |
| 2-1 | 12 | 73.8 | **Hard**: plant, pit, skip from inside the floor; a wrong warp to price. |
| 2-2 | 21 | 81.5 | Water. Whirlpools, start and pole leave 20.9. |
| 2-3 | 7 | 56.8 | **Hard**: skip from inside the floor, by a fish. |
| 2-4 | 20* | 16.5 | Speed. |
| 3-1 | 26 (fireworks below) | 60.8 | **Open**: about 1.4 frames. |
| 3-2 | 22 | 152 | Skip from inside the floor, by a Koopa. |
| 3-3 | 43 (fireworks below) | 150 | Skip from inside the floor, by the balance lift. |
| 3-4 | 20* | 16.4 | Speed. |
| 4-1 | 23 | 32.8 | Speed. |
| 4-2 | 22 | 52.4 | Speed and the start in the air. (Any%: 13, the wrong warp, **hard**.) |
| 4-3 | 21 | 32.9 | Speed, with lifts. |
| 4-4 | 21* | 45.5 | 8 frames missing: a shaft at columns 93 to 95. Maze. |
| 5-1 | 33 (fireworks below) | 145 | Skip by a bullet. |
| 5-2 | 17 | 34.8 | Speed, start and pole, 5.5 to spare; no skip. |
| 5-3 | 43 | 143.9 | As 1-3, by a Koopa. |
| 5-4 | 21* | 18.0 | Speed. |
| 6-1 | 8 | 27.6 | 3.8 frames missing: the pole's approach. |
| 6-2 | 23 | 90.6 | Skip by a shell; the vine. |
| 6-3 | 33 (fireworks below) | 39.2 | Speed, with lifts. |
| 6-4 | 21* | 16.7 | Speed. |
| 7-1 | 19 | 127 | **Hard**: skip by a beetle, set up in three walls; cannons. |
| 7-2 | 22 | 81 | As 2-2, nearly exact. |
| 7-3 | 22 (7 from 2-3's play) | 72 | As 2-3. |
| 7-4 | 21* | 30 | Speed. Maze. |
| 8-1 | 23 | 26.3 | Speed. |
| 8-2 | 21 | 132 | Skip by a bullet, about 4 frames to spare. |
| 8-3 | 12 (fireworks if 2 are lost) | 16.2 | Start and pole; he is at the speed limit. |
| 8-4 | every frame | 180 | **Hard**: no rule. Wall jump, turn, water; a wrong warp to exclude. |

\* The level ends at an axe.

"Speed" means that the speed limit, and a start like 1-1's, leave less than a frame rule or close to it. "Skip" is explained below.

## What came up in several levels

1. **A grab at the pole can skip the walk to the castle.** If he takes the pole *rising*, at Y 165 to 167, `$746` becomes 2 one or two frames later instead of 115 to 175. The movie does so at 12 of its 24 poles: 1-3, 2-1, 2-3, 3-1,
   3-2, 3-3, 5-1, 5-3, 6-2, 7-1, 7-3, 8-2. He gets there by bouncing off an enemy beside the pole, or from inside the floor. So the pole theorem has two outcomes, and each level proves what the second one costs to reach.
2. **Walls and floor do not always stop him.** With a foot more than 4 pixels deep in a solid tile he is pushed the way he is *moving*, one pixel a frame (`ImpedePlayerMove`). Beside a pit he gets into the floor that way and
   runs there at full speed (1-3, 2-1, 2-3, 3-2, 3-3, 5-3, 7-3). "He cannot get into the floor here" should be one finite check for any area.
3. **How far the screen is behind him** is something he can buy, a pixel a frame at a wall. It decides which enemies are loaded, and the wrong warps: 4-2 (any%), 2-1 and 8-4 (the last two only by hand; both probably out of
   reach). One general bound with a price is needed.
4. **What is handed from level to level**: size and fire (a dead Bowser saves the bridge, 60 to 170 frames; **the movie is therefore not the fastest way through 1-3**, where it takes a mushroom), the pointer `$751`
   (8-4), and the timer's digits at the grab: with a last digit of 1, 3 or 6 there are fireworks, so saving a few frames can cost a hundred (2-1, 3-1, 3-3, 6-3, 8-3).
5. **`$77F` stands still while he grows** (59 or 63 frames). Those frames come on top of the frame rule.
6. **Things that move him without his own routine**: sideways lifts (faster than he runs; 1-3, 3-3, 5-3, 2-4), whirlpools (2-2, 7-2), a vine with Left and Right together (145 pixels in one frame; 6-2, read also for 2-1, 3-1, 5-2, 4-2),
   the mazes (always back by 1,024 pixels, in the enemies' turn; 4-4, 7-4, 8-4). In 4-4 the screen's left edge becomes negative.
7. **Full enemy slots** change what the game does: the star flag, the maze's test, the pipe's plant, the wrong warp of 4-2.
8. **Where an enemy must be exact**, not "anywhere": 2-1, 2-3, 3-1, 3-2, 5-1, 5-3, 6-2, 7-1, 7-3, 8-2, all of them at the pole or at the way into the floor.
9. **The castles 1-4 to 7-4 end alike**: 1 + 186 or 187 + 257 frames when Bowser is gone, no time bonus. One theorem serves them.
10. **Areas are shared**: 1-3 and 5-3, 1-4 and 6-4, 2-2 and 7-2, 2-3 and 7-3, 2-4 and 5-4 have the same maps and differ in `$6CC` (more enemies, narrower lifts), and area `$25` ends 1-1, 1-2, 2-2, 4-2 and 7-2.

## Places where the movie may not be the best

- **3-1**: 24.4 frames are lost inside a pipe, probably on purpose. A rule needs about 1.4 frames less than the start and the pole trick leave.
- **1-3**: a small Mario without mushroom and flower is 25 frames behind at 2-1. A walk-skipping grab in 1-3 would put him ahead. The search for one failed.
- **7-3**: 2-3's play, in the same map, is 15 frames faster; a rule would need 22, and 7 from there.

## What the shared Lean files take for granted

The files that every level is meant to use ([Play/Area.lean](../lean/Smb/Level/Play/Area.lean) and what stands on it) ask certain things of every state of play. Each of them was tested, at the instruction where it is used, in the warpless
movie and in four others, with [tools/premises](../tools/premises/README.md). Where a premise fails, it is false in that level. Where it does not fail, nothing is proved.

### False in some level

| Premise | Where it is | Fails in | What to do |
|---|---|---|---|
| The other player is in the same level: `$763` = level, `$766` = world | `lateG`, Play/Area.lean | **every level but 1-1** (a game of one leaves both at 0) | **Done**: the area says whether it is for two players |
| Play ends in mode 1 or 3 | `Area.Late.mode`, `Area.lateOk`, the same file | **all 8 castles**: the axe sets mode 2 | **Done**: mode 2 is allowed |
| Buffer 1 goes up to offset 52 at most, buffer 2 to 33 | `cleanRam` (Goal/OneOne.lean), `Committed 52 33` (Rows, Calls, Play/Start, Play/Area), `bufCells` (Sum/Solve.lean) | 2-1 (60), 4-1 (67, any% only; 45 in the warpless movie), 8-2 (67) | Open. 60 needs only another number. 67 is a real overflow |
| Buffer 2 is empty, or it is the one to send next | `Area.Between.two`, `startBox`, `gateBox`, `loadCut` | 4-1 (488 frames, any%), 8-2 (475 frames), from the flagpole to the end of the level | Goes with the overflow, see [memory corruption](memory-corruption.md) |
| The selector `$773` is 0 or 6 | `selBox` (Play/Start.lean), `selRow` (Upload.lean), `loadCut` | all 8 castles, one frame each: 8, Bowser's palette | Another case of the upload, in castles |
| Enemies set his vertical speed to 0, 1, `$FC` or `$FE` | `colliding.loose` (Sum/Check.lean), `airs` (Play/Body.lean) | 2-3, 4-1, 5-1, 5-2, 5-3, 6-3, 7-1, 7-3, 8-2, 8-3, 8-4: a stomp there gives `$FD`; 7-2: 2 | Make the set the area's. In 1-1 the smaller set is needed, so it cannot just be made wider |
| Behind the enemies' turn he is where he was (`Drift`) | Play/Body.lean, `foes` in Play/Frames.lean | 1-3, 3-3, 5-3 (lifts that move sideways); 2-2, 7-2 (whirlpools, which also change `$433`); 8-4 (the maze sets him, the screen and the loader back by four pages, in the enemies' turn) | `Pushed` in that turn for lifts, as already planned for 1-2; more for the others |
| No lift carries him: `$3A1` = 0 | `Stride.edge`, in `Steer` | 1-3, 3-3, 5-3 | The same |
| He is dry: `$704` = 0, `$74E` ≠ 0, gravity `$70A` of a jump or fall on land | `Fall.Dry`, `vOk`, LaunchStep, Paced | 2-2, 7-2, 8-4 (water) | Swimming needs its own movement theorem |
| He does not climb: `$1D` is 0 to 2 | `Falls`, `Walks` | 6-2 (he passes a vine). Every flagpole, but there `$0E` is no longer 8 | A vine joint |
| The collision keeps his forward speed or makes it 0 | `colliding` | all 8 castles: the axe sets it to `$18` | It ends play, so a cut there is enough |
| The slots `$30` to `$32` are below `$30` | `Timed` in Play/ClockArea.lean | 3-1, 5-2, 6-4, 7-4, 8-3, 8-4 (hammers) | Belongs to 1-1's `clock`. Another area needs its own |

**1-2 fails only the first of these** in the five movies. The checks of its frames, which cover all play, found one more: a lift touched from the side.

Two things break a premise by the disassembly, though these movies do not show it: a springboard (`$70E` is not 0, `Dry.spring`), and a wrong way in the mazes of 4-4 and 7-4, which sets him back as in 8-4.

### Found later, by the surveys of the worlds

- `$398` (the vine's flag) becomes 2 in 2-1, 3-1 and 4-2, where he hits a vine block and runs on (two vine objects).
- In 4-4 the maze's first loop makes the screen's left edge negative (page `$FF`). A premise "left edge below `$FF00`" (`Stride`) must allow it.
- On 6-2's vine, Left and Right together move him 145 pixels in one frame.

### True everywhere in these movies

The stack pointer and the flags at the cuts; the sizes of the timers' digits; `$778`, `$776`, `$787`; the count `$77F` (`PhaseStep`); the loader works in order and leaves him and the screen alone;
his routine moves the screen on by 0 to 3 pixels, together with the loader's count; forward speed at most 40; `moveRam` keeps `Falls`; the right foot's probe; an injury sets `$0E` to 9 to `$C`, and he
dies only small; buffer 2 reaches exactly 144 in every load. The handler needed more than one frame in play five times (four times in 4-2, once in 8-4): that only makes a run slower, so the bounds hold.
