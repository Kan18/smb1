import Smb.Level.Surface.UnstruckArea

/-! # Nothing is struck, no coin is touched, and the first buffer is left alone up to the enemies: on the way to the pole -/
namespace Smb.Level.Surface.Unstruck
open Smb.Sum Smb.Level.Play Open

set_option maxRecDepth 100000 in
theorem soon_gate : soon.gateOk nearHints cells = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_head : soonKit.headOk headOf = true := by native_decide

end Smb.Level.Surface.Unstruck
