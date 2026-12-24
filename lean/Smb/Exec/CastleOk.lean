import Smb.Exec.Castle

/-!
# The walk to the castle, run natively

In the compiled library `Smb`, in a module of its own, for the reason given in `Smb.Exec.LaunchOk`.
-/
namespace Smb.Exec.Launch

/-- Nothing known of `$1D`. -/
theorem castle_any : castleOk true 0 [0, 1, 2] castleGoal 65 = true := by native_decide
/-- His first three movements are on the ground. -/
theorem castle_ground : castleOk true 3 [0, 1, 2] castleGoal 76 = true := by native_decide
/-- And his moving direction is still left, as after a grab on the way back to the pole, and nothing pushes him. -/
theorem castle_left : castleOk false 3 [2] castleGoal 77 = true := by native_decide
/-- One frame more is too many each time. -/
theorem castle_sharp : (castleOk true 0 [0, 1, 2] castleGoal 66 || castleOk true 3 [0, 1, 2] castleGoal 77 || castleOk false 3 [2] castleGoal 78) = false := by native_decide

end Smb.Exec.Launch
