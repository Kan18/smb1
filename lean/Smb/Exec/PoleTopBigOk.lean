import Smb.Exec.PoleTop

/-! # `topRule`, run natively, for big Mario, upright and crouching. -/
namespace Smb.Exec.PoleBase
theorem top_big_ok : (topOk 0 0 && topOk 0 4) = true := by native_decide
end Smb.Exec.PoleBase
