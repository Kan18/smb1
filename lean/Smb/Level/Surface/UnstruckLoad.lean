import Smb.Level.Surface.UnstruckArea

/-! # The loader in the areas right of the last block -/
namespace Smb.Level.Surface.Unstruck
open Smb.Sum Smb.Level.Play Open Bed

set_option maxRecDepth 100000 in
theorem soon_load1 : (entriesFor soonBase [Map.part1]).routineOk (poleLoader Map.part1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_load2 : (entriesFor soonBase [Map.part2]).routineOk (poleLoader Map.part2) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_load1 : (entriesFor lastBase [tail1]).routineOk (poleLoader tail1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_load2 : (entriesFor lastBase [tail2]).routineOk (poleLoader tail2) 0xAF92 0xF9 = true := by native_decide

set_option maxRecDepth 100000 in
theorem sheet_soon : Bed.sheetOk last soon soonSheet = true := by native_decide
set_option maxRecDepth 100000 in
theorem sheet_last : Bed.sheetOk last last_ lastSheet = true := by native_decide

end Smb.Level.Surface.Unstruck
