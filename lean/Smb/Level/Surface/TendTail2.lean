import Smb.Level.Surface.TendKit

/-! # The check of the second half with the pole's flag, before the star flag (see TendKit.lean) -/
namespace Smb.Level.Surface.Tend

set_option maxRecDepth 100000 in
theorem tail_between : between.tailOk = true := by native_decide

end Smb.Level.Surface.Tend
