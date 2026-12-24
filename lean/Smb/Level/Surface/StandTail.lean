import Smb.Level.Surface.CastleSliding
import Smb.Level.Surface.LateKit

/-!
# The second half of the frame of a low grab: the checks

He took the pole in this frame and is at `$A2` to `$A4` at the enemies. `FlagpoleRoutine` ends the slide at once: `$0E` is 5 behind it, wherever the flag is (`low_flag`). The rest of the half
is that of `slidTail`: his cells, the map (`way`), the loader's cells and `$73D` stay up to the loader's cut. Asked besides: the flag is in the sixth slot (`flagSlot`) and no block bounces.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The heights of a low grab. -/
def lows : List UInt8 := [0xA2, 0xA3, 0xA4]
def lowPre : Cells := [(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, .set [3]), (0xCE, .set lows)]
/-- `$AF32` to `$AF35`: he is at the foot of the pole. -/
theorem low_flag : last.casesOk flagHints 0xAF32 0xAF35 0xF9 flagRanges [(lowPre, [(0x0E, .set [5])])] = true := by native_decide

def lowCut : Cut where
  pc := 0xAF32
  pre x := x.s == 0xF9 && x.p.sub (.set flags) && low x && lowPre.all fun d => (known last.G x d.1).sub d.2
  after x := [pastBox x 0xAF35 flagRanges [(0x0E, .set [5])]]

/-- At the enemies. -/
def lowFoes : Cells := sorted ([(0x0E, .set [4]), (0x1D, .set [3]), (0xCE, .set lows), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] ++ flagSlot ++ slotCells ++ idle ++ way ++
  Surface.bodyC)
def lowBox : Box := { extEntry 0xAEF6 0xF9 with cells := lowFoes }
def lowTail : Follow := { held := slotAt ++ gripCellsAt ++ wayHeld, loose := [(0x26, .set [0]), (0x27, .set [0])] }
def lowCuts : List (Play.Kind × Cut × Follow) := [(.must, lowCut, lowTail), (.must, loadCutM, lowTail)]
def lowHints : String :=
  let h := gripTailHints ++ "\ntrack 14\ntrack 1b\ntrack 1d\ntrack ce\n" ++ trackAll idle ++ Map.markHints ++ colHints ++ trackAll way
  h ++ moreReads way (last.text ++ h)

set_option maxRecDepth 100000 in
theorem low_tail : last.tripOk lowHints none none lowTail lowCuts [lowBox] [] = true := by native_decide

end Smb.Level.Surface.Home
