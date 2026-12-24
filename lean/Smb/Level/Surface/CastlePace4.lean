import Smb.Level.Surface.CastlePace

/-! # Part 4 of the table of his speed and place (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem pace_table4 : paceOk ((walkPart 4).map paceCase) = true := by native_decide

end Smb.Level.Surface.Home
