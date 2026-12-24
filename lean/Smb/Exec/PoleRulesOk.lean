import Smb.Exec.PoleRules

/-! # `base` against the closed form of the collision, run natively: small, big, big crouching. -/
namespace Smb.Exec.PoleBase
theorem rules_ok : (rulesOk 1 0 && rulesOk 0 0 && rulesOk 0 4) = true := by native_decide
end Smb.Exec.PoleBase
