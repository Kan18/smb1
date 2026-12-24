import Smb.Exec.CastleFoot

/-!
# The walk out of the stairs in front of the pole: how far he gets

As `CastleFoot`, for a longer time: 96 movements on the ground, and then 4 anywhere. A push is allowed whenever he has no speed. `underFrom`: in the first `n` layers he has gained no
more than `goal`.
-/
namespace Smb.Exec.Launch

def underFrom (k : Nat) (xs : List LX) (K n goal : Nat) : Bool :=
  let ls := layersFrom true k xs K
  (List.range n).all fun i => ls[i]!.all fun e => decide (e.2 ≤ goal)

def stairGain : Nat := 31312
theorem stair_count : castleOkFrom true 96 footStarts stairGain 100 = true := by native_decide
/-- 76 movements. -/
theorem stair_under76 : underFrom 96 footStarts 100 77 22096 = true := by native_decide
/-- 95 movements. -/
theorem stair_under95 : underFrom 96 footStarts 100 96 29392 = true := by native_decide

end Smb.Exec.Launch
