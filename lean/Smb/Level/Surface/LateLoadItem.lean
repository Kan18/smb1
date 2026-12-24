import Smb.Level.Surface.LateLoad

/-! # The loader with something in the sixth slot, and at the castle -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem load_item : late.familiesOk lateLoad .top 0xAF8F 0xAF92 0xF9 [⟨lateWrites ++ slotCellsOf 5, [poleItem]⟩] = true := by native_decide
set_option maxRecDepth 100000 in
theorem load_rest : late.familiesOk lateLoad .top 0xAF8F 0xAF92 0xF9 [⟨lateWrites, restCases⟩] = true := by native_decide
set_option maxRecDepth 100000 in
theorem load_star : late.familiesOk lateLoad .top 0xAF8F 0xAF92 0xF9 (allSlots.map starFam) = true := by native_decide

#print axioms load_item
#print axioms load_rest
#print axioms load_star

end Smb.Level.Surface
