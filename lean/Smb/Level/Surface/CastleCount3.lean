import Smb.Level.Surface.CastlePace

/-! # Part 3 of the table of the loader's pixel count (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem count_table3 : last.casesOk footHints 0xB14C 0xB15A 0xF5 countRanges (((List.range 40).map (40 * 3 + ·)).flatMap fun m => turns.map (countCase m)) = true := by native_decide

end Smb.Level.Surface.Home
