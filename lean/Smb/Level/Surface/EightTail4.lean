import Smb.Level.Surface.EightKit

/-! # The second half of a frame in `last` with `$CE`, for Mario on the pole -/
namespace Smb.Level.Surface.Eighth
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem tail_g4 : TailG 4 := by unfold TailG; native_decide

end Smb.Level.Surface.Eighth
