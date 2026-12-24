import Smb.Bound.SweepDropOrder
import Smb.Level.Play.Checks

/-! The single runs around a death in the bonus room: the frame of the death by the masks, the first one after the last life, and those that leave the game over. -/
namespace Smb.Bound.Sweep.Drop
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play

theorem downed_start : downed.startOk [0x0E, 0x757, 0x77A, 0x762, 0x759] = true := by native_decide
theorem downed_hear : hearOk downed frameHints = true := by native_decide
theorem down_ok : ([0, 5] : List UInt8).all (fun v => ([0, 1] : List UInt8).all (downOk v)) = true := by native_decide

theorem first_ok : ([0, 5] : List UInt8).all (fun v => ([0, 1] : List UInt8).all fun p =>
    sweeps (fun m => among (overs v) (entry m.node.g)) (tuned (melody eventNo) overOrd) 60000 (firstNode v p)) = true := by native_decide

theorem zeros_ok : ([0, 5] : List UInt8).all (fun v => (zeros v).all fun r => sweeps Titles.begins (tuned (melody silent) overOrd) 60000 r) = true := by
  native_decide

theorem turns0 : (turns 0).all (fun r => sweeps (pays Reload.rows 154) halfOrd 60000 r) = true := by native_decide
theorem turns5 : (turns 5).all (fun r => sweeps (paysHalf HalfLoad.arrival HalfLoad.rows 154) halfOrd 60000 r) = true := by native_decide

end Smb.Bound.Sweep.Drop
