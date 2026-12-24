import Smb.Level.Surface.StrollRimPole

/-! # On the pole behind the slide, the screen's left edge from `$B68` to `$B6A`: the tables (see `StrollRimPole`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem stays_rim : last.casesOk poleFeetHints 0xB0E9 0xB15D 0xF5 backStaysRanges rimStays = true := by native_decide
set_option maxRecDepth 100000 in
theorem over_rim : last.casesOk poleFeetHints 0xB0E9 0xB15D 0xF5 backRanges rimOver = true := by native_decide

end Smb.Level.Surface.Home
