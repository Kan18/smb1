import Smb.Level.Surface.LullArea

/-! # The loader of `lullLast` -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

set_option maxRecDepth 100000 in
theorem last1 : (entriesFor lastBase [tail1]).routineOk (Open.poleLoader tail1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem last2 : (entriesFor lastBase [tail2]).routineOk (Open.poleLoader tail2) 0xAF92 0xF9 = true := by native_decide

end Smb.Level.Surface.Rest
