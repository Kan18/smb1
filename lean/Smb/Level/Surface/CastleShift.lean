import Smb.Level.Surface.CastlePace

/-! # The table of the scroll (see `CastlePace`) -/
namespace Smb.Level.Surface.Home

theorem shift_table : last.casesOk footHints 0xB14C 0xB15A 0xF5 shiftRanges (edges.flatMap fun n => turns.map (shiftCase n)) = true := by native_decide

end Smb.Level.Surface.Home
