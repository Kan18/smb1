import Smb.Level.Surface.FairLists

/-!
# The slow check of `FairLists`

His collision with the blocks at any place and height, for his height and speed: `$B15A` to `$B15D` in thirteen parts. About two minutes.
-/
namespace Smb.Level.Surface.Falling

theorem run_checked : runOk = true := by native_decide

#print axioms run_checked
end Smb.Level.Surface.Falling
