import Smb.Bound.SweepRoomPhaseOrder
import Smb.Bound.SweepRoomMasks

/-! # `$77F` in the first run of the load of the bonus room -/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Level

/-- The step writes neither `$77F` nor `$747`. -/
def leavesTwo (n : Node) : Bool := writesIn (fun a => a != 0x77F && a != 0x747) n
def unfrozen (n : Node) : Node := ⟨n.reg, paint n.g [(0x747, .set [0])]⟩

/-- An order that forgets nothing. -/
def forgetless : Order := { pinch := fun _ => 0, memo := fun _ => false }

/-- The first run, not frozen: it moves `$77F`. The sweep forgets `$747`, so its value is put back at `$80F0`. -/
def firstPhases (rows : List Ranked) : Bool := passes (halting firstOrder [0x80F0] leavesTwo) 60000 leaving fun m =>
  quiet m.node.g && tocks forgetless firstOrder leaves77F (inRank rows 41 0) (fun _ => false) (unfrozen m.node)

theorem RoomLoad.firstPhased : firstPhases (phaseRows RoomLoad.base) = true := by native_decide

end Smb.Bound.Sweep
