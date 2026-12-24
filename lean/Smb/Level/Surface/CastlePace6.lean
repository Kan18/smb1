import Smb.Level.Surface.CastlePace

/-! # Part 6 of the table of his speed and place (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem pace_table6 : paceOk ((walkPart 6).map paceCase) = true := by native_decide

end Smb.Level.Surface.Home
