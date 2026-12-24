import Smb.Level.Surface.TendKit

/-! # The check of the first half from normal control (see TendKit.lean) -/
namespace Smb.Level.Surface.Tend

set_option maxRecDepth 100000 in
theorem head8 : headOk [8] = true := by native_decide

end Smb.Level.Surface.Tend
