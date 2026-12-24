import Smb.Level.Play.EndingPhasePays

/-! # The check of `EndingPhasePays` without a star flag -/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

set_option maxRecDepth 100000 in
theorem gone_frame : passing.frameOk arrivedHints goneSt resting (cutsOf arrivedJoints) = true := by native_decide

end Smb.Level.Play
