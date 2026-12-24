import Smb.Level.Surface.PurseCuts

/-! # A check of `PurseCuts`: `$0E` = 3 in an even frame -/
namespace Smb.Level.Surface.Purse

set_option maxRecDepth 100000 in
theorem even3 : awayOk evenC 3 = true := by native_decide

end Smb.Level.Surface.Purse
