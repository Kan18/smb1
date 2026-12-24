import Smb.Level.Play.Checks
import Smb.Level.Surface.WalkData
import Smb.Level.Play.EarlyLoaderData

/-!
# 1-1's surface before the flagpole is loaded, for every frame of play

As `early`: until the level loader has reached column 192 there is no tile of the pole, no flag and no castle. Unlike in the
areas of `Smb.Level.Pipe`, Mario may enter the bonus pipe here: `$0E` = 3 at the end of a frame.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

def walk : Area := .ofText walkText

def walkLoaderHints : String := earlyLoaderHints

set_option maxRecDepth 100000 in
theorem walk_loader : walk.routineOk walkLoaderHints 0xAF92 0xF9 = true := by native_decide
theorem walk_limits : walk.limitsOk = true := by native_decide
theorem walk_push : walk.pushOk = true := by native_decide
theorem walk_leaves : walk.leaves = [] := by native_decide
theorem walk_last : walk.lastCol = 202 := by native_decide
theorem walk_end : walk.listEnd = 0x62 := by native_decide
theorem walk_loads : walk.loadFits 11 = true := by native_decide
theorem walk_spec : walk.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

end Smb.Level.Surface
