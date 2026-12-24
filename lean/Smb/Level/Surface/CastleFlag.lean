import Smb.Level.Surface.CastleDown

/-! # The flag comes down: the table of `FlagpoleRoutine` (see `CastleDown`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem flag_table : last.casesOk flagHints 0xAF32 0xAF35 0xF9 flagRanges flagCases = true := by native_decide

end Smb.Level.Surface.Home
