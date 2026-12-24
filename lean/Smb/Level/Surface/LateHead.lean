import Smb.Level.Surface.LatePower
import Smb.Level.Surface.LateMid

/-! # The check of the first half of a frame in `late`: only a power-up changes a slot, and it takes the sixth -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem late_head : late.tripOk (lastHints ++ pole ++ slide) (some (0xAEF6, [bodyBox 0xAEF6])) none headKept (cuts2 lateHead) [gateBox stRoam] [] = true := by native_decide

#print axioms late_head

end Smb.Level.Surface
