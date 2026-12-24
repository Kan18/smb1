import Smb.Level.Play.Handler
import Smb.Level.Play.RoomData
import Smb.Level.Play.FrameData

/-!
# 1-1's bonus room

The screen is locked, the enemy slots are empty and the level loader never runs: its call is not reached. Relation 0
ties the enemy list's cursor to the room's list; 1, 2 and 5 are as in the main area, and 3 and 4
say nothing new.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def room : Area := .ofText roomText

set_option maxRecDepth 100000 in
theorem room_frame : room.frameOk frameHints [] loading [] = true := by native_decide

theorem room_ext : room.ext.size = 0 := by native_decide

theorem room_spec : room.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)

set_option maxRecDepth 100000 in
theorem room_start : room.startOk (watched [] loading) = true := by native_decide

/-- **A handler run in 1-1's bonus room.** From any state that fits the condition it is fault-free, takes one frame, and
returns into such a state again, with the screen and the loader where they were (`Trail loading []`), or into one after a death or
a change of area, unless it leaves the level. -/
theorem room_handler {c : Plan.Core} (he : Entry room.Between c) (stay : ¬ room.Exits c) :
    Safe room.spec c ∧ ∀ n c', Tick room.spec c n c' →
      n = 1 ∧ Entry (fun r => (room.Between r ∧ Trail loading [] c.p.ram r) ∨ room.Off r) c' :=
  Area.handler (js := []) room_start room_frame (fun i hi => absurd hi (by rw [room_ext]; omega)) he (fun _ h => absurd h List.not_mem_nil) stay trivial

/-- Play in the bonus room as a leg, given a timing invariant. -/
theorem room_leg {T : Nat} (I : Cls) (fits : ∀ q c, I q c → Entry room.Between c)
    (stay : ∀ q c, q < T → I q c → ¬ room.Exits c)
    (step : ∀ q c c', q + 1 < T → I q c → Tick room.spec c 1 c' → Entry room.Between c' →
      Trail loading [] c.p.ram c'.p.ram → I (q + 1) c') :
    Leg room.spec T I fun _ c => Entry room.Off c :=
  Area.leg (js := []) room_start room_frame (fun i hi => absurd hi (by rw [room_ext]; omega)) I fits stay
    (fun _ _ _ _ _ h => absurd h List.not_mem_nil) (fun _ _ _ _ => trivial) step

#print axioms room_leg
end Smb.Level.Play
