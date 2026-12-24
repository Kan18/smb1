import Smb.Level.Surface.Last
import Smb.Level.Surface.LateMid

/-!
# Who does not hold the pole at the enemies does not hold it at the end of the frame: the checks

In `last`, from `$AEF6` to `$8178`, with nothing said of the slots or of his place. Only the flagpole's routine makes `$0E` 5, and only from 4. The run is cut in front of that
routine (`$AF32`) and behind it (`$AF35`): between the pieces `$0E` is told again. The first piece takes about four minutes.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- `$0E` where he does not hold the pole. -/
def offV : VS := .set [3, 6, 8, 9, 0xA, 0xB, 0xC]
def offM : Follow := { held := [], loose := [(0x0E, offV)] }
def offBox (pc : UInt16) : Box := { extEntry pc 0xF9 with cells := (0x0E, offV) :: bodyC }
def plainBox (pc : UInt16) : Box := { extEntry pc 0xF9 with cells := bodyC }
def offPiece (pc e : UInt16) : Bool := last.tripOk (tailHints ++ slide) (some (e, [plainBox e])) none offM [] [offBox pc] []
theorem off_foes : offPiece 0xAEF6 0xAF32 = true := by native_decide

end Smb.Level.Surface.Steer
