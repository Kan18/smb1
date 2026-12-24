import Smb.Exec.PoleSoon

/-! # The last 4 frames, run natively. A module of its own, for the reason given in `Smb.Exec.LaunchOk`. -/
namespace Smb.Exec.PoleSoon
theorem four_ok : layersOk far 4 = true := by native_decide
end Smb.Exec.PoleSoon
