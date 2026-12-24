import Smb.Level.Surface.CastlePace

/-! # Part 0 of the table of his speed and place (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem pace_table0 : paceOk ((walkPart 0).map paceCase) = true := by native_decide

end Smb.Level.Surface.Home
