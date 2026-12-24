import Smb.Level.Surface.VoidWay

/-! # The loader, the start and the way to the pause test in `soonV` and `lastV` -/
namespace Smb.Level.Surface.Void
open Smb.Sum Smb.Level.Play Bed

set_option maxRecDepth 100000 in
theorem soonV1 : (entriesFor soonB [Map.part1]).routineOk (Open.poleLoader Map.part1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem soonV2 : (entriesFor soonB [Map.part2]).routineOk (Open.poleLoader Map.part2) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem lastV1 : (entriesFor lastB [tail1]).routineOk (Open.poleLoader tail1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem lastV2 : (entriesFor lastB [tail2]).routineOk (Open.poleLoader tail2) 0xAF92 0xF9 = true := by native_decide

set_option maxRecDepth 100000 in
theorem soon_gate : soonK.gate nearHints = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_gate : lastK.gate nearHints = true := by native_decide

end Smb.Level.Surface.Void
