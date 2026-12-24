import Smb.Level.Surface.CastleDown

/-! # Sliding down the pole, a table for the screens `screens[0]!` and `stages[0]!` (see `CastleDown`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem slide_table00 : slideOk stages[0]! screens[0]! = true := by native_decide

end Smb.Level.Surface.Home
