import Smb.Level.Surface.CastlePace

/-! # Part 2 of the table of his speed and place (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem pace_table2 : paceOk ((walkPart 2).map paceCase) = true := by native_decide

end Smb.Level.Surface.Home
