import Smb.Level.Surface.TendKit

/-! # The check of the first half while he is hurt (see TendKit.lean) -/
namespace Smb.Level.Surface.Tend

set_option maxRecDepth 100000 in
theorem headA : headOk [0xA] = true := by native_decide

end Smb.Level.Surface.Tend
