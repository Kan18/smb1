import Smb.Level.Surface.BedArea

/-! # The loader of `bedWalk` and of `bedNear`: it draws the floor of a column when it comes to it -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem bedWalk_loader : bedWalk.routineOk (bedLoader walkLoaderHints) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem bedNear_loader : bedNear.routineOk (bedLoader Map.mapHints) 0xAF92 0xF9 = true := by native_decide

end Smb.Level.Surface.Bed
