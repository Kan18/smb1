import Smb.Exec.PoleBase

/-! # At the foot of the flagpole, run natively. A module of its own, for the reason given in `Smb.Exec.LaunchOk`. -/
namespace Smb.Exec.PoleBase
theorem base_ok : baseOk = true := by native_decide
end Smb.Exec.PoleBase
