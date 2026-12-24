import Smb.Level.Surface.TendArea
import Smb.Level.Surface.BedCellsLoad

/-! # The loader of `tended` -/
namespace Smb.Level.Surface.Tend
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed

set_option maxRecDepth 100000 in
theorem loader1 : (entriesFor tendBase [tail1]).routineOk (cellLoader Map.mapHints tail1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem loader2 : (entriesFor tendBase [tail2]).routineOk (cellLoader Map.mapHints tail2) 0xAF92 0xF9 = true := by native_decide
theorem tended_loads : tended.Loads := entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads loader1
  · exact Area.loads loader2

end Smb.Level.Surface.Tend
