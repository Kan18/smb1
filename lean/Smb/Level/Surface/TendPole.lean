import Smb.Level.Surface.TendKit

/-! # The check of the second half on the pole (see TendKit.lean) -/
namespace Smb.Level.Surface.Tend

set_option maxRecDepth 100000 in
theorem pole_ok : gripOk = true := by native_decide

end Smb.Level.Surface.Tend
