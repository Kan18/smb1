import Smb.Exec.PoleSoon

/-! # The 3 frames before them, run natively. A module of its own, for the reason given in `Smb.Exec.LaunchOk`. -/
namespace Smb.Exec.PoleSoon
theorem seven_ok : layersOk farther 7 = true := by native_decide
end Smb.Exec.PoleSoon
