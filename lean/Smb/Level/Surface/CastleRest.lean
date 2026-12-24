import Smb.Level.Surface.CastlePace

/-! # No scroll, and his height (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem rest_table : last.casesOk footHints 0xB14C 0xB15A 0xF5 edgeRanges (blocks.flatMap fun b => stills.map (restCase b)) = true := by native_decide
theorem fall_table : last.casesOk fallHints 0xB0E9 0xB14C 0xF5 fallRanges (falls.map fallCase) = true := by native_decide
theorem flat_table : last.casesOk fallHints 0xB0E9 0xB14C 0xF5 flatRanges [flatCase 0xA0, flatCase 0xB0] = true := by native_decide
theorem start_pace : paceOk (startList.map paceStart) = true := by native_decide

end Smb.Level.Surface.Home
