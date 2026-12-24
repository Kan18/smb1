import Smb.Level.Surface.CastlePace

/-! # Part 7 of the table of his speed and place (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem pace_table7 : paceOk ((walkPart 7).map paceCase) = true := by native_decide

end Smb.Level.Surface.Home
