import Smb.Level.Surface.LullArea

/-! # The loader of `lullWalk` and `lullSoon` -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

set_option maxRecDepth 100000 in
theorem walk_loader : lullWalk.routineOk (Open.poleLoaderOf walkLoaderHints [] []) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon1 : (entriesFor soonBase [Map.part1]).routineOk (Open.poleLoader Map.part1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon2 : (entriesFor soonBase [Map.part2]).routineOk (Open.poleLoader Map.part2) 0xAF92 0xF9 = true := by native_decide

end Smb.Level.Surface.Rest
