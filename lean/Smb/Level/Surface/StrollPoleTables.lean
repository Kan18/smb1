import Smb.Level.Surface.StrollPole

/-! # His routine and the collision on the pole with `$0E` = 5, at any height: the tables (see `StrollPole`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem stays_table : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 staysRanges staysCases = true := by native_decide
set_option maxRecDepth 100000 in
theorem goes_table : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 goesRanges goesCases = true := by native_decide
set_option maxRecDepth 100000 in
theorem pole_air_table : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 poleAirRanges poleAirCases = true := by native_decide
set_option maxRecDepth 100000 in
theorem pole_block_table : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 poleFeetRanges poleBlockCases = true := by native_decide
theorem off_air_table : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 stayRanges offAirCases = true := by native_decide
theorem off_block_table : last.casesOk poleFeetHints 0xB15A 0xB15D 0xF5 footRanges offBlockCases = true := by native_decide

end Smb.Level.Surface.Home
