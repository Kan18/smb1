import Smb.Bound.SweepRoom00
import Smb.Bound.SweepRoom01
import Smb.Bound.SweepRoom02
import Smb.Bound.SweepRoom10
import Smb.Bound.SweepRoom11
import Smb.Bound.SweepRoom12
import Std.Tactic.BVDecide

namespace Smb.Bound.Sweep.RoomLoad

theorem valid {v w : UInt8} (hv : v < 2) (hw : w < 3) : roomOk arrival base 43 v w = true := by
  have a : v = 0 ∨ v = 1 := by revert hv; bv_decide
  have b : w = 0 ∨ w = 1 ∨ w = 2 := by revert hw; bv_decide
  rcases a with rfl | rfl <;> rcases b with rfl | rfl | rfl
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked10
  · exact checked11
  · exact checked12

#print axioms valid

end Smb.Bound.Sweep.RoomLoad
