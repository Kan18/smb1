import Smb.Level.Surface.MapKit

/-!
# Hints for the frame checks of `mapped`: what he does to the tiles

Four stores in his part of a frame put a tile into the block buffer at `($06),Y`: the mark `$23` for a block he bumps (`$BD4B`), 0 for a coin on
top of that block (`$BE35`) and for a coin or the axe he touches (`$DE20`). Rows 8 to 10 hold only tiles that are never bumped or picked up in
`mapped`, so none of them is there; but the row, in `$02` and Y, and the tile, in `$03` and A, have to stay together from the read at `$E41B` to the store.

* The rows are kept apart as below 7, 7, 8 to 10, 11 and 12. Row 7 is apart for the pipe tops (`pipeHints`). The coin on a block is one row higher, so 11 and 12 are
  apart from each other too, and row 10 from 8 and 9 behind the subtraction at `$BE28`. The routines from the bump to that store have an instance for each row.
* The calm tiles are single values, so that the test for solid tiles (`$DF8F`) has an instance for each.
* The tests for climbable tiles, coins and vines are followed inside their callers, since their summaries would forget A.
-/
namespace Smb.Level.Surface.Map

def rowHints : String := "
splitcb 2 e41f e431 70 80 b0 c0
splitcb 2 dcc4 dcf6 70 80 b0 c0
splitcb 2 df8f dfb8 70 80 b0 c0
splitcb 2 bced be40 70 80 b0 c0
splitcb 2 8a6b 8a6b 70 80 b0 c0
splitcb 2 8642 8642 70 80 b0 c0
splitcb 2 be1f be40 80 a0 b0 c0
psplit bd9b 2
psplit be1f 2
psplit be02 2
splitcb 2 dcfe dd1d 70 80 b0 c0
splitcb 2 dd73 ddb1 70 80 b0 c0
splitcb 2 de05 de22 70 80 b0 c0
splitcb 2 debd dee6 70 80 b0 c0
psplit de1c 2
inline dfa1
inline df9a
inline debd
inline dedd
"

def calmHints : String := "
splitab e41d e41e 10 12 13 14 15 16 23 24 25 26 61 62
splitcb 3 e41f e431 10 12 13 14 15 16 23 24 25 26 61 62
splitab e431 e431 10 12 13 14 15 16 23 24 25 26 61 62
splitab dcc4 dcf6 10 12 13 14 15 16 23 24 25 26 61 62
splitab df8f dfb8 10 12 13 14 15 16 23 24 25 26 61 62
"

end Smb.Level.Surface.Map
