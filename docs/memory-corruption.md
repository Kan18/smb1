# Memory corruption in Super Mario Bros.

The proof of World 1-1 assumes that the game's picture buffers do not overflow. This page says what happens when they do, why the assumption is harmless to state and hard to drop, and what it means for a theorem about the whole game.
The byte-level facts are in [buffer semantics](buffer-semantics.md) and the [cell map](buffer-cell-map.md). **Nothing on this page is proved in Lean**; it comes from reading the code and from replays.

## The mechanism

Whatever the game wants to change on the screen is first written as a record into buffer 1, which starts at `$0301` and has room for 63 bytes. `$0300` holds how full it is, and nobody checks it. Behind it lies `$0340`, the fill level of buffer 2,
into which the level loader draws the next column of the level.

| Record | Bytes |
|---|---:|
| Points (an enemy beaten, a coin) | 14 |
| A block that is struck, or put back | 10 |
| The colours that turn; Mario's palette | 7 |
| The timer | 6 |

**Four awards and the timer are 4 x 14 + 6 = 62 bytes.** If a block is struck at that moment, the first byte of its record lands exactly on `$0340`: the low byte of the block's address on the screen, 64 x ((row + 2) mod 4) + 2 x (column mod 16).
The next column is then drawn that far behind buffer 2, over memory that belongs to the game.

The awards have to come within a window of four frames, because an upload empties the buffer: the loader waits between two columns, and the game sends only one of the two buffers each frame. An enemy's points are written 5 or 6 frames after the hit.

What can be reached, by the value on `$0340`:

| `$0340` | Reaches | Effect |
|---|---|---|
| `$3A` to `$57` | `$0398`, the number of vines | the next vine block goes wrong: see below |
| `$44` to `$60` | `$03A1`, the scroll of a lift | the camera jumps by the value minus 1, 35 pixels for a blank tile; `$7F` carries Mario along |
| from `$86` | `$03E4` on, the blocks waiting to be put back | tiles written to the map |
| `$92` to `$AD` | `$03EE`, which of two block objects is next | the next struck block writes to other cells of page 0 |

Longer overflows change the first record of buffer 2 and can stop the game for good, waiting for a sprite-0 hit at `$8150`.

## Runs that end the game early

HappyLee's run ([TASVideos #1715](https://tasvideos.org/1715M)) reaches the axe of 8-4 in frame 17,866 of our count. In December 2026 two runs by the author of [ratnes](https://github.com/mikolalysenko/ratnes) appeared that are faster, using one frame of controller 2.
We followed them instruction by instruction:

1. In 2-1 he beats four enemies in the same frame, and strikes the brick of column 68, row 7, six frames later, with 62 bytes in the buffer. `$0340` = `$48`, and an empty tile, `$24`, lands on `$0398`: the game believes in 36 vines.
2. He strikes the vine block of column 83. The game removes "all vines" with indexes from beyond its tables. One of them erases the high byte of a return address on the stack.
3. The routine returns to `$0090`, into a table of screen positions. He has put `6C 4A 17` there, by striking three coin blocks at the right times: `jmp ($174A)`, a jump to the address that the two controllers hold.
4. For this one frame he holds A + Select on controller 1 and Left + A on controller 2: `$82A0`, in the title screen's world select. The game is in World 8.

One run goes on to 8-4 and is there in frame 15,895. In the other, the erasing also hits the pointer to the level's objects; the loader reads old score numbers as an axe, he touches it in 2-1, and the game goes to its ending in frame 5,797, though the level is not 8-4.

**So a bound for the whole game has to say what it is about:** controller 1 only (then this jump goes nowhere, but other uses of the overflow are not excluded), or runs that never corrupt memory this way. 2-1 is also on the route without warps.

## `$03EE`

`$03EE` says which of the two block objects the next struck block uses, 0 or 1. It was long an open question whether play can change it to something else. It can:

- **3-2**, brick of column 126, row 4: `$24`, or `$EF` if the camera passes pixel 1920 in the frame in which the enemies die.
- **1-2**, brick of column 62, row 4: `$47`. Four enemies beaten by two fireballs in the same frame.

Both were built as input from power-on, with controller 1 only, and replayed in two emulators. Only blocks in rows 0, 4 and 8 (the ground's bottom row aside) at page columns 9 to 15 can do it: in 1-2, 1-3, 1-4, 3-2, 4-2, 4-3, 5-3, 6-1, 6-4 and 7-1. **1-1 has none.**
We found no use for it. The one value that would save time, `$50` in 4-2, seems out of reach.

## What it means for World 1-1

- The buffer can overflow there in principle, but the only bad byte on `$0340` is that of a block struck at offset 62 (or 57), or of Mario's palette.
- Before the bonus pipe he can strike blocks only at columns 16 and 20 to 24, and too few enemies have been loaded by then. Behind the exit pipe there are two goombas. What remains is the way without the pipe, which is too slow for the bound.
- To turn this into a proof, `$0300` gets a limit from a count of all records that can fall into one window (at most 140 bytes), and every check of a frame has to be repeated with buffers that hold anything. That is being done, and is not in this repository yet.

In 4-1 and 8-2 the assumption cannot be kept at all: there the recorded runs themselves write 67 bytes at the flagpole, without harm.
