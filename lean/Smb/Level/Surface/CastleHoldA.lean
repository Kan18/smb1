import Smb.Level.Surface.CastleHold

/-! # On the pole with `$0E = 5`: the tables, for the screens `screens[0]!` (see `CastleHold`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem hang_table0 : hangOk screens[0]! = true := by native_decide
set_option maxRecDepth 100000 in
theorem next_table0 : nextOk screens[0]! = true := by native_decide

end Smb.Level.Surface.Home
