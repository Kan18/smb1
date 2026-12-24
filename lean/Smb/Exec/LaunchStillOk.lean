import Smb.Exec.LaunchStill

/-!
# The launch check without a push in the first frame, run natively

In a module of its own, for the reason given in `Smb.Exec.LaunchOk`.
-/
namespace Smb.Exec.Launch

theorem still_ok : verifiedX (firstsX 16) goalStill framesStill = true := by native_decide

/-- `firstsX 16` has what `layersX` of `Launch366` keeps of the first frame, with the gain cut down to 16. -/
theorem still_first : firstIn starts366 goal366 frames366 16 (firstsX 16) = true := by native_decide

end Smb.Exec.Launch
