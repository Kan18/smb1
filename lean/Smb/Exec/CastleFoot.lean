import Smb.Exec.CastleFrom

/-!
# The walk to the castle from the foot of the pole, for every `$45`

As `CastleFrom`, with `$45` = 3 too (Left and Right held at low speed). `earlyFrom`: in the first `n` layers he has gained no more than `goal`.
-/
namespace Smb.Exec.Launch

def earlyFrom (k : Nat) (xs : List LX) (K n goal : Nat) : Bool :=
  let ls := layersFrom false k xs K
  (List.range n).all fun i => ls[i]!.all fun e => decide (e.2 ≤ goal)

abbrev footStarts : List LX := anyStarts [0, 1, 2, 3]
/-- Nothing known of `$1D`. -/
theorem free_count : castleOkFrom false 0 footStarts castleGoal 65 = true := by native_decide
/-- His first three movements are on the ground. -/
theorem ground_count : castleOkFrom false 3 footStarts castleGoal 76 = true := by native_decide
/-- The same two counts if a block may push him by a pixel whenever he has no speed. -/
theorem free_pushed : castleOkFrom true 0 footStarts castleGoal 65 = true := by native_decide
theorem ground_pushed : castleOkFrom true 3 footStarts castleGoal 76 = true := by native_decide
/-- From a fraction below `$30` 77 movements are too few for every `$45`. -/
theorem still_count : castleOkFrom false 3 footStarts 22480 77 = true := by native_decide
/-- In them he gains no more than a pixel. -/
theorem ground_early : earlyFrom 3 footStarts 76 4 256 = true := by native_decide
theorem free_early : earlyFrom 0 footStarts 65 1 256 = true := by native_decide
theorem still_early : earlyFrom 3 footStarts 77 3 256 = true := by native_decide
theorem left_early : earlyFrom 3 (anyStarts [2]) 77 3 256 = true := by native_decide
theorem slow_early : earlyFrom 3 slowStarts 77 3 256 = true := by native_decide

/-- One frame more is too many, and so are 76 if only two movements are on the ground. -/
theorem foot_sharp : (castleOk false 0 [0, 1, 2, 3] castleGoal 66 || castleOk false 3 [0, 1, 2, 3] castleGoal 77 || castleOk false 2 [0, 1, 2, 3] castleGoal 76) = false := by native_decide

end Smb.Exec.Launch
