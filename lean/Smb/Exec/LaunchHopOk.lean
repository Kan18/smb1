import Smb.Exec.LaunchHop

/-!
# The launch check with frames of air, run natively

In a module of its own, for the reason given in `Smb.Exec.LaunchOk`.
-/
namespace Smb.Exec.Launch

theorem hop_ok : verifiedHop pipeHop = true := by native_decide

/-- The start set has every first frame from rest, with the gain cut down to 16. -/
theorem hop_first : firstHopIn pipeHop 16 start = true := by native_decide

end Smb.Exec.Launch
