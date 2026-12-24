import Smb.Level.Surface.MapKit

/-!
# Hints for the frame checks of `mapped`: an enemy over a tile that was hit

`EnemyToBGCollisionDet` (`$DFC1`) reads the tile under an enemy, and where it is `$23`, the mark of a block that was just hit, it writes 0
over it (`$E007`). Rows 8 to 10 of the block buffer never hold `$23` in `mapped`, so the store is never in them; but the row `$02` and the
tile have to stay together from the read at `$E41B` to the store. The hints keep the rows below 8, 8 to 10 and above 10 apart, and
`$23` apart from the tiles below and above it, first in `$03` and then in A. `$E1B5`, the test for tiles that are not solid, is followed
inside its caller, since its summary would forget A.
-/
namespace Smb.Level.Surface.Map

def markHints : String := "
splitcb 2 e41f e431 80 b0
splitcb 2 e3a8 e3ac 80 b0
splitcb 2 dff5 e007 80 b0
splitcb 2 e1b5 e1c7 80 b0
splitcb 3 e41f e431 23 24
splitab e431 e431 23 24
splitab e3a8 e3ac 23 24
splitab dff5 e007 23 24
splitab e1b5 e1c7 23 24
inline e1b5
"

end Smb.Level.Surface.Map
