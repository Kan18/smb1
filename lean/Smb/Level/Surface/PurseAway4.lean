import Smb.Level.Surface.PurseCuts

/-! # A check of `PurseCuts`: `$0E` = 4 in an odd frame without a hammer -/
namespace Smb.Level.Surface.Purse

set_option maxRecDepth 100000 in
theorem away4 : awayOk oddC 4 = true := by native_decide

end Smb.Level.Surface.Purse
