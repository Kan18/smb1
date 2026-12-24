import Smb.Level.Surface.CastleDown

/-! # Sliding down the pole, a table for the screens `screens[2]!` and `stages[2]!` (see `CastleDown`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem slide_table22 : slideOk stages[2]! screens[2]! = true := by native_decide

end Smb.Level.Surface.Home
