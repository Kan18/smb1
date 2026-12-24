import Smb.Exec.Launch366

/-!
# The launch check without the level, run natively

In the compiled library `Smb`, in a module of its own, for the reason given in `Smb.Exec.LaunchOk`.
-/
namespace Smb.Exec.Launch

theorem launch366_ok : verifiedX starts366 goal366 frames366 = true := by native_decide

end Smb.Exec.Launch
