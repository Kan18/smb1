import Smb.Level.Surface.HaltKit

/-!
# The second half of a frame in `last`, for a Mario of any size in normal control

As `halt_tail8` with `$756` free. He may be hurt (`$0E` = `$A`) and need not die.
-/
namespace Smb.Level.Surface.Halt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride

/-- At the enemies in normal control, his size open. -/
def wideS : List Box := [tailBox [] 8 [(0x70B, .set [0])] [(0x747, .set [0])]]

set_option maxRecDepth 100000 in
theorem halt_wide8 : lastKit.tail wideS (foes [0x70B] []) lastKit.tailBack := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface.Halt
