import Smb.Level.Surface.PurseCuts

/-! # A check of `PurseCuts`: the frame counter -/
namespace Smb.Level.Surface.Purse

set_option maxRecDepth 100000 in
theorem nine_ok : nineOk = true := by native_decide

end Smb.Level.Surface.Purse
