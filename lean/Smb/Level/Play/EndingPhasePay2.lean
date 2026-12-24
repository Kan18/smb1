import Smb.Level.Play.EndingPhasePays

/-! # The check of `EndingPhasePays` with the star flag in slot 2 -/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

set_option maxRecDepth 100000 in
theorem pays_frame2 : passing.frameOk arrivedHints (paysSt 2) resting (cutsOf (paysJoints 2)) = true := by native_decide

end Smb.Level.Play
