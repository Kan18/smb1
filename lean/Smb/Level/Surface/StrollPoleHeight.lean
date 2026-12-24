import Smb.Level.Surface.StrollPole

/-! # His routine leaves `$CE` alone on the pole with `$0E` = 5: the table, height by height (see `StrollPole`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem height_table : last.casesOk holdHints 0xB0E9 0xB15A 0xF5 goesRanges heightCases = true := by native_decide

end Smb.Level.Surface.Home
