import Smb.Level.Surface.VoidKit
import Smb.Level.Surface.BedCellsLoad

/-! # The loader's check in `void` -/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed

set_option maxRecDepth 100000 in
theorem loader1 : (entriesFor base [tail1]).routineOk (loader tail1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem loader2 : (entriesFor base [tail2]).routineOk (loader tail2) 0xAF92 0xF9 = true := by native_decide
theorem loads : void.Loads := entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads loader1
  · exact Area.loads loader2
theorem one_ext : void.ext.size = 1 := by native_decide

end Smb.Level.Surface.Void
