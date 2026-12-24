import Smb.Exec.PoleTop

/-! # `topRule`, run natively, for small Mario. -/
namespace Smb.Exec.PoleBase
theorem top_ok : topOk 1 0 = true := by native_decide
end Smb.Exec.PoleBase
