import Smb.Level.Room.SideArea

/-!
# Play in the bonus room keeps the cells of `roomKept`

The way out of the room needs the area pointer (`$750 = $A5`, page 10) and the cells of `carried`, on which `openRoom` says
nothing. Play in the room does not change them: `keptRoom`, `openRoom` with these, passes the same frame check.
-/
namespace Smb.Level.Room
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem keptRoom_frame : keptRoom.frameOk frameHints [] loading [] = true := by native_decide

set_option maxRecDepth 100000 in
theorem keptRoom_start : keptRoom.startOk (Smb.Level.Play.watched [] loading) = true := by native_decide

theorem keptRoom_ext : keptRoom.ext.size = 0 := by native_decide

theorem keptRoom_spec : keptRoom.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

/-- As `openRoom_handler`. -/
theorem keptRoom_handler {c : Plan.Core} (he : Entry keptRoom.Between c) (stay : ¬ keptRoom.Exits c) :
    Safe keptRoom.spec c ∧ ∀ n c', Tick keptRoom.spec c n c' →
      n = 1 ∧ Entry (fun r => (keptRoom.Between r ∧ Trail loading [] c.p.ram r) ∨ keptRoom.Off r) c' :=
  Area.handler (js := []) keptRoom_start keptRoom_frame (fun i hi => absurd hi (by rw [keptRoom_ext]; omega)) he
    (fun _ h => absurd h List.not_mem_nil) stay trivial

#print axioms keptRoom_handler
end Smb.Level.Room
