import Smb.Level.Surface.CastlePace

/-! # Part 3 of the table of his speed and place (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem pace_table3 : paceOk ((walkPart 3).map paceCase) = true := by native_decide

end Smb.Level.Surface.Home
