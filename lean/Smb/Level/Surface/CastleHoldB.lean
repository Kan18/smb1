import Smb.Level.Surface.CastleHold

/-! # On the pole with `$0E = 5`: the tables, for the screens `screens[1]!` (see `CastleHold`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem hang_table1 : hangOk screens[1]! = true := by native_decide
set_option maxRecDepth 100000 in
theorem next_table1 : nextOk screens[1]! = true := by native_decide

end Smb.Level.Surface.Home
