import Smb.Exec.PoleRight

/-! # `rightOk`, run natively. A module of its own, for the reason given in `Smb.Exec.LaunchOk`. -/
namespace Smb.Exec.PoleRight
theorem right_ok : rightOk = true := by native_decide
end Smb.Exec.PoleRight
