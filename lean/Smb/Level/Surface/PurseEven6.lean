import Smb.Level.Surface.PurseCuts

/-! # A check of `PurseCuts`: `$0E` = 6 in an even frame -/
namespace Smb.Level.Surface.Purse

set_option maxRecDepth 100000 in
theorem even6 : awayOk evenC 6 = true := by native_decide

end Smb.Level.Surface.Purse
