import Smb.Level.Surface.TendKit

/-! # The check of the second half behind the star flag's call (see TendKit.lean) -/
namespace Smb.Level.Surface.Tend

set_option maxRecDepth 100000 in
theorem tail_behind : behind.tailOk = true := by native_decide

end Smb.Level.Surface.Tend
