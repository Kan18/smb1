import Smb.Level.Surface.CastleDown

/-! # Sliding down the pole, a table for the screens `screens[0]!` and `stages[1]!` (see `CastleDown`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem slide_table01 : slideOk stages[1]! screens[0]! = true := by native_decide

end Smb.Level.Surface.Home
