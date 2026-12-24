import Smb.Level.Surface.HaltPole

/-! # The first half of a frame from normal control, in `last` -/
namespace Smb.Level.Surface.Halt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride

set_option maxRecDepth 100000 in
theorem halt_head : last.tripOk (nearHints ++ "\ntrack 1d\ntrack 746\ntrack 756\n" ++ pole) (some (0xAEF6, lastS)) none waiting (cuts2 headS) [gateBox stS] [] = true := by native_decide

end Smb.Level.Surface.Halt
