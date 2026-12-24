import Smb.Level.Surface.PurseCuts

/-! # A check of `PurseCuts`: normal control in an odd frame without a hammer -/
namespace Smb.Level.Surface.Purse

set_option maxRecDepth 100000 in
theorem odd_ok : oddOk = true := by native_decide

end Smb.Level.Surface.Purse
