import Smb.Level.Surface.BedArea

/-! # `bedWalk` and `bedNear`: the limits, and what runs of itself -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride

theorem bedWalk_limits : bedWalk.limitsOk = true := by native_decide
theorem bedNear_limits : bedNear.limitsOk = true := by native_decide
theorem bedWalk_push : bedWalk.pushOk = true := by native_decide
theorem bedNear_push : bedNear.pushOk = true := by native_decide
theorem bedWalk_move : bedWalk.stretchAt frameHints [8, 0xA] [] = true := by native_decide
theorem bedNear_move : bedNear.stretchAt frameHints [8, 0xA] [] = true := by native_decide

end Smb.Level.Surface.Bed
