import Smb.Level.Surface.CastleHold

/-! # On the pole with `$0E = 5`: the tables, for the screens `screens[2]!` (see `CastleHold`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem hang_table2 : hangOk screens[2]! = true := by native_decide
set_option maxRecDepth 100000 in
theorem next_table2 : nextOk screens[2]! = true := by native_decide

end Smb.Level.Surface.Home
