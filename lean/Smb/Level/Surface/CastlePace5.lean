import Smb.Level.Surface.CastlePace

/-! # Part 5 of the table of his speed and place (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem pace_table5 : paceOk ((walkPart 5).map paceCase) = true := by native_decide

end Smb.Level.Surface.Home
