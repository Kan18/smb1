import Smb.Level.Surface.TendKit

/-! # The check of the second half before the pole's flag is there (see TendKit.lean) -/
namespace Smb.Level.Surface.Tend

set_option maxRecDepth 100000 in
theorem tail_before : before.tailOk = true := by native_decide

end Smb.Level.Surface.Tend
