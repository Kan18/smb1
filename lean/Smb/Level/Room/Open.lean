import Smb.Bound.SweepRoomLeg

/-!
# Play in 1-1's bonus room, with free coins, lives and second player

`openRoom` is `room` with any values in the cells of `roomFree`: coins, lives, the cells of the player who is not on, and
cells the room does not use. `RoomStart.entry` gives `Entry openRoom.Between`, not `Entry room.Between`, since the text of `room` has the
one-player values there. The frame check passes all the same, so play in the room can use this area.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

set_option maxRecDepth 100000 in
theorem openRoom_frame : openRoom.frameOk frameHints [] loading [] = true := by native_decide

set_option maxRecDepth 100000 in
theorem openRoom_start : openRoom.startOk (watched [] loading) = true := by native_decide

theorem openRoom_ext : openRoom.ext.size = 0 := by native_decide

theorem openRoom_spec : openRoom.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

/-- As `room_handler`. -/
theorem openRoom_handler {c : Plan.Core} (he : Entry openRoom.Between c) (stay : ¬ openRoom.Exits c) :
    Safe openRoom.spec c ∧ ∀ n c', Tick openRoom.spec c n c' →
      n = 1 ∧ Entry (fun r => (openRoom.Between r ∧ Trail loading [] c.p.ram r) ∨ openRoom.Off r) c' :=
  Area.handler (js := []) openRoom_start openRoom_frame (fun i hi => absurd hi (by rw [openRoom_ext]; omega)) he
    (fun _ h => absurd h List.not_mem_nil) stay trivial

/-- As `room_leg`. -/
theorem openRoom_leg {T : Nat} (I : Cls) (fits : ∀ q c, I q c → Entry openRoom.Between c)
    (stay : ∀ q c, q < T → I q c → ¬ openRoom.Exits c)
    (step : ∀ q c c', q + 1 < T → I q c → Tick openRoom.spec c 1 c' → Entry openRoom.Between c' →
      Trail loading [] c.p.ram c'.p.ram → I (q + 1) c') :
    Leg openRoom.spec T I fun _ c => Entry openRoom.Off c :=
  Area.leg (js := []) openRoom_start openRoom_frame (fun i hi => absurd hi (by rw [openRoom_ext]; omega)) I fits stay
    (fun _ _ _ _ _ h => absurd h List.not_mem_nil) (fun _ _ _ _ => trivial) step

#print axioms openRoom_leg
end Smb.Level.Play
