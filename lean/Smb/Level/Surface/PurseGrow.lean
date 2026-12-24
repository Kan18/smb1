import Smb.Level.Surface.PurseCuts

/-! # A check of `PurseCuts`: a fresh power-up grows -/
namespace Smb.Level.Surface.Purse

set_option maxRecDepth 100000 in
theorem grow_ok : growOk = true := by native_decide

end Smb.Level.Surface.Purse
