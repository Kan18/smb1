import Smb.Exec.PoleEdge

/-! # `edgeOk`, run natively. A module of its own, for the reason given in `Smb.Exec.LaunchOk`. -/
namespace Smb.Exec.PoleRight
theorem edge_ok : edgeOk = true := by native_decide
end Smb.Exec.PoleRight
