import Smb.Level.Surface.BedCellsArea

/-! # `cellWalk`, `cellSoon` and `cellLast`: the limits, and what runs of itself -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride

theorem cellWalk_limits : cellWalk.limitsOk = true := by native_decide
theorem cellSoon_limits : cellSoon.limitsOk = true := by native_decide
theorem cellLast_limits : cellLast.limitsOk = true := by native_decide
theorem cellWalk_push : cellWalk.pushOk = true := by native_decide
theorem cellSoon_push : cellSoon.pushOk = true := by native_decide
theorem cellLast_push : cellLast.pushOk = true := by native_decide
theorem cellWalk_move : cellWalk.stretchAt frameHints [8, 0xA] [] = true := by native_decide
theorem cellSoon_move : cellSoon.stretchAt frameHints [8, 0xA] [] = true := by native_decide
theorem cellLast_move : cellLast.stretchAt frameHints [8, 0xA] [] = true := by native_decide

end Smb.Level.Surface.Bed
