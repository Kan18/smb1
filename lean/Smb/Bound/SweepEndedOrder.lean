import Smb.Bound.SweepFellOrder
import Smb.Bound.SweepTitlesOrder
import Smb.Bound.SweepOverMasks
import Smb.Bound.SweepHalfMasks

/-!
# After the last life, for either halfway page of the other player: the masks

The masks of `SweepOverMasks` with `v` (0 or 5) in `$762`, and without what they say of the level that was left: the enemies, the blocks,
the page, his state (`$1D`) and the star flag (`$746`). The game over does not read these cells. If the other player goes on, `$75B` and `$762` have changed places, so the load
starts at page `v`.
-/
namespace Smb.Bound.Sweep.Ended
open Smb.Abs

/-- What play leaves behind and the game over does not look at. -/
def stale : Cells := forget (span 0x16 6 ++ [0x3E8, 0x3E9] ++ span 0x500 0x1A0 ++ span 0x6A1 13 ++ [0x71A, 0x1D, 0x746])

def freed (l : Cells) (n : Node) : Node := ⟨n.reg, paint n.g (stale ++ l)⟩

/-- The screens of the game over. -/
def screens (v : UInt8) : List Node := Over.screens.map (freed [(0x762, .set [v])])
/-- The next handler run clears the game. -/
def zeros (v : UInt8) : List Node := Over.zeros.map (freed [(0x762, .set [v])])
/-- The other player goes on, from page `v`. -/
def turns (v : UInt8) : List Node := Over.turns.map (freed [(0x75B, .set [v]), (0x762, .set [0])])
def overs (v : UInt8) : List Node := screens v ++ zeros v ++ turns v

/-- The first run after the last life, behind the upload. -/
def firstNode (v p : UInt8) : Node :=
  between 0x80C6 regP (paint (doneG v p) ((0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]))

end Smb.Bound.Sweep.Ended
